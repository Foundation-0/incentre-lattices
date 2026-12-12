PY ?= python3
ML_PY ?= $(PY)
export WEIGHTS := 0
export CUDA_VISIBLE_DEVICES :=
export HF_HUB_OFFLINE := 1
export OPENBLAS_NUM_THREADS := 1
export OMP_NUM_THREADS := 1
export PYTHONDONTWRITEBYTECODE := 1
STRICT := -std=c11 -Wall -Wextra -Werror -pedantic
SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer

.PHONY: check search exact codec sanitize benchmark clean

check: exact search codec sanitize

build:
	mkdir -p $@

build/opt: src/sphere_cover_opt.c | build
	$(CC) $(STRICT) -O3 $< -lm -o $@

build/quant.so: src/antipodal_quant.c | build
	$(CC) $(STRICT) -O3 -fPIC -shared $< -lm -o $@

search: build/opt build/quant.so
	build/opt > build/search.json
	$(PY) -I -B verify_exact_q.py --check-search build/search.json
	cat build/search.json

sanitize: | build
	$(CC) $(STRICT) $(SAN) src/sphere_cover_opt.c -lm -o build/opt_san
	$(CC) $(STRICT) $(SAN) -DTEST_QUANT src/antipodal_quant.c -lm -o build/quant_san
	ASAN_OPTIONS=detect_leaks=1 build/opt_san > build/search_san.json
	ASAN_OPTIONS=detect_leaks=1 build/quant_san

# Compare the complete output against the committed receipt in each mode.
define replay
	set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
	  $(1) $$mode $(2).py > build/$(3).json; \
	  cmp $(3).json build/$(3).json; \
	done
endef

codec: build/quant.so
	set -e; for mode in '-I -B' '-I -O -B' '-I -B -W error'; do \
	  $(PY) $$mode verify_exact_q.py --check-codec build/quant.so; \
	done

exact: | build
	$(call replay,$(PY),verify_exact_q,certificate)
	$(call replay,$(PY),finite,finite)

benchmark: build/quant.so
	$(call replay,$(ML_PY),rank_control,rank)
	$(call replay,$(ML_PY),bench_smollm2_sphere,benchmark)

clean:
	$(RM) build/opt build/quant.so build/opt_san build/quant_san \
	      build/search.json build/search_san.json build/certificate.json \
	      build/finite.json build/rank.json build/benchmark.json
