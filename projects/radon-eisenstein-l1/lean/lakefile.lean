import Lake
open Lake DSL

package «radon-eisenstein-l1» where

lean_lib AxiomFreeInt where
lean_lib RadonSpectralGap where
lean_lib EisensteinPolyiamondBifurcation where
lean_lib FiniteL1CutObstruction where

@[default_target]
lean_lib RadonEisensteinL1 where
