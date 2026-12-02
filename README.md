# Non-Symplectic Involutions of O'Grady's Tenfolds: Lagrangian Rigidity, Quotient Primitive Vanishing, and the Monodromy--Discriminant Dichotomy

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Subject:** Algebraic Geometry (`math.AG`)  
**License:** MIT (`LICENSE`)

## Summary

This repository contains the paper (`paper/main.tex`, `paper/main.pdf`), a standalone zero-Mathlib Lean 4.35.0 formalization (`lean/OG10InvolutionRigidity2026.lean`), and an independent pure-stdlib Python 3 verification script (`scripts/verify_og10_involution_rigidity.py`) establishing:

1. **Rank-1 Uniqueness & Stack Monodromy--Discriminant Dichotomy (Theorem A):** Gives an elementary congruence proof (`q(H) == 12 (mod 18)`) recovering the unique rank-1 involution lattice `NS(X) = <2>` (`div = 1`) of Billi--Grossi (*IMRN* 2025, Tables 6--7, Entry 81), and establishes a dichotomy for Deligne--Mumford period stacks: every divisibility-1 stack `M_{2d}^{(1)}(OG10)` carries a nontrivial connected finite étale discriminant double cover `tilde{M}_{2d}^{(1)}` (degree 1 on coarse quotients at `d = 1` and on `M_U`; degree 2 ramified along O'Grady's divisor for `d >= 2`), every divisibility-3 stack (`d == 6 (mod 9)`) has trivial discriminant monodromy, and `M_cubic` lifts canonically into `tilde{M}_U subset tilde{M}_2^{(1)}` where `-R_H = iota_fiber o R_Theta`.
2. **Non-Circular LSV Sign Resolution & Exact Symmetric Rank-`r` Polynomials (Theorem B):** Building on Billi--Giovenzana--Giovenzana--Grossi (*Math. Ann.* 395 (2026), 98, Prop. 3.3 & Lemma 3.4), proves unconditionally via Ancona--Cavicchi--Laterveer--Saccà (*J. LMS* 2025) and Shen--Yin (*Duke Math. J.* 2022) that `Tr(iota_fiber^* | H^{2k}(J(Y))) = sum_{a+b=2k} (-1)^b h^{a,b}(OG10)` and `e(Fix(iota_fiber)) = -38,496`, resolving `lambda(iota_fiber) = -1` unconditionally and ruling out both `chi = 1` and `chi = det` (leaving `chi in {chi_disc, det * chi_disc}`). Also gives exact typo-free symmetric rank-`r` trace polynomials in `s = r - 11` with uniform lower bound `>= 154` (`>= 308` Euler gap at every rank `r`) and proves the non-circular equivalence `lambda(-R_H) = -1 <=> [L] in SH^{10}(X, Q)`.
3. **Quotient Primitive Vanishing & Pointwise Invariant-Cycle Obstructions (Theorem C):** Unconditionally on LSV `J(Y)`, `iota_fiber^* = -1` on all 20 extra Hodge classes in `(V_{(2,2)}^*)^{SO(22)}`. Under `lambda(iota) = -1` on `NS = <2>`, `P^2(X/iota) = P^{10}(X/iota) = 0` (`b_{10}^+ = b_8^+ = 19,298` with identical Hodge numbers) and `P^6(X/iota) = W_{23} =~ T(X)(-2)`; pointwise, `iota^* = -1` on all 6 extra Hodge classes in `(V_{(2,2)}^*)^{SO(23)}` and `(iota x iota)^* = -1` on both `T(X) otimes W_{23} subset H^8(X x X)` and `(H^8 . T(X)) otimes W_{23} subset H^{24}(X x X)`.
4. **Lagrangian Fixed Locus `L = Fix(iota)`, Hilbert Trace, & Degree-2 Cokernel Bound (Theorem D):** Unconditionally `i^*(t) = (1/2) H_L^2`, `p_1(L) = -(3/4) H_L^2`, `p_2(L) = (15/64) H_L^4`, and `[L]_{SH}^2 = (3/16384) I_5^2`. Under `lambda(iota) = -1`: `[L] = (14/3) H^5 - (35/12) H^3 t + (7/24) H t^2`, `deg_H(L) = 17,920`, `L(iota, O_X(kH)) = T_{OG10}(k) = (7/3) k(2k^2+1)(k^2+2)` (for all even `k` unconditionally and for all odd `k` under uniform `+1` linearization across components of `L`), `Sym^2 H^0(X, H) -> H^0(X, 2H)^+` has cokernel of dimension at least `21`, and two Atiyah--Singer `chi_y`-Lefschetz Chern identities hold (`c_1 c_4 = -254,520` and `7(c_1^3 c_2 - 3 c_1 c_2^2 - c_1^2 c_3) + 45 c_2 c_3 = -5,092,920`).
5. **Canonical Rigidity `K_L = 3 H_L` & All Six Twisted HRR Polynomials (Theorem E):** Assuming `lambda(iota) = -1` and `c_1(L) = mu H_L` (`mu in Q`), elimination yields `105(mu + 3) P_6(mu, 1) = 0` with `P_6` root-free in `P^1(F_7)`, uniquely forcing `mu = -3` (`K_L = 3 H_L`), all 7 exact Chern numbers, the shift law `chi(L, O_L(k H_L)) = T_{OG10}(2k - 3)`, and all 6 integral twisted HRR polynomials `chi(L, Omega^p_L(k H_L))` (`p = 0..5`) with exact Serre duality.

Ruling out `chi = det * chi_disc`, proving connectedness and `c_1(L) in Q H_L` on `L = Fix(iota)`, constructing algebraic cycles realizing `gamma_6`, and the general Hodge conjecture for `OG10` remain **open**.

## Lean 4.35.0 Theorem Index (`lean/OG10InvolutionRigidity2026.lean`)

11 standalone zero-Mathlib theorems (zero `sorry`, `admit`, `axiom`, `native_decide`, or `set_option`; standard core axioms `[propext, Classical.choice, Quot.sound]` only):

| # | Lean Declaration | Paper Reference |
|---|---|---|
| 1 | `thm1_rank1_involution_uniqueness` | Theorem A(1) |
| 2 | `thm2_monodromy_discriminant_dichotomy_and_LSV` | Theorem A(2)--(3) |
| 3 | `thm3_o26_newton_lsv_shen_yin_sign_and_conditional_mod3` | Theorem B(2)--(3) (`O(26)` Newton engine) |
| 4 | `thm4_universal_rank_r_lefschetz_polynomials` | Theorem B(1) |
| 5 | `thm5_o26_newton_quotient_primitive_vanishing_and_signs` | Theorem C (`O(26)` Newton engine) |
| 6 | `thm6_unique_L_cycle_and_equivariant_hilbert` | Theorem D(1)--(3) |
| 7 | `thm7_deg2_cokernel_and_K3n_comparison` | Theorem D(3) |
| 8 | `thm8_KL3_unique_rational_root` | Theorem D(4), E(1) |
| 9 | `thm9_all7_chern_numbers_and_universal_shift_law` | Theorem E(2)--(3) |
| 10 | `thm10_all_twisted_omega_hrr_integrality_and_serre` | Theorem E(4) |
| 11 | `thm11_universal_KL3_cross_check_K3_K32_K33` | Section 5 (`K3`, `K3^[2]`, `K3^[3]`) |

## Reproduction

```bash
# 1. Verify standalone Lean 4.35.0 proofs (0 errors, 0 warnings, standard axioms only)
lean -DwarningAsError=true lean/OG10InvolutionRigidity2026.lean

# 2. Run independent pure-stdlib Python 3 verifier (5 checks + 6 genuine input-perturbation negative controls)
PYTHONOPTIMIZE=1 python3 -O scripts/verify_og10_involution_rigidity.py
PYTHONOPTIMIZE=1 python3 -O scripts/verify_og10_involution_rigidity.py --run-negative-controls

# 3. Rebuild deterministic PDF (3 passes)
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex \
          && pdflatex -interaction=nonstopmode -halt-on-error main.tex \
          && pdflatex -interaction=nonstopmode -halt-on-error main.tex)

# 4. Verify SHA-256 checksums
shasum -a 256 -c SHA256SUMS.txt
```
