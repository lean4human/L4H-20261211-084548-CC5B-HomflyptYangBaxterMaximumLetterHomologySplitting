import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (alphabetTail degree cutoff : ℕ),
      let K := Polynomial ℤ
      let Word (d : ℕ) := Fin d → Fin (alphabetTail + 1)
      let topLetter := Fin.last alphabetTail
      let Mask := (d : ℕ) → Word d → Prop
      let full : Mask := fun d w =>
        ∀ a : Fin (alphabetTail + 1), a.val ≠ 0 → ∃ j : Fin d, w j = a
      let topCount (d : ℕ) (w : Word d) : ℕ :=
        (Finset.univ.filter (fun j : Fin d => w j = topLetter)).card
      let filtered : Mask := fun d w => full d w ∧ topCount d w ≤ cutoff
      let quotient : Mask := fun d w => full d w ∧ cutoff < topCount d w
      let Chains (keep : Mask) (d : ℕ) := {w : Word d // keep d w} →₀ K
      let crossing (d : ℕ) (j : Fin d) :
          (Word (d + 1) →₀ K) →ₗ[K] (Word (d + 1) →₀ K) :=
        Finsupp.linearCombination K (fun w =>
          let a := w j.castSucc
          let b := w j.succ
          let swapped := Function.update (Function.update w j.castSucc b) j.succ a
          if a < b then
            Finsupp.single w (1 - Polynomial.X) + Finsupp.single swapped Polynomial.X
          else Finsupp.single swapped 1)
      let leftWall (d : ℕ) : (Word (d + 1) →₀ K) →ₗ[K] (Word d →₀ K) :=
        Finsupp.linearCombination K
          (fun w => Finsupp.single (fun j : Fin d => w j.succ) 1)
      let rightWall (d : ℕ) : (Word (d + 1) →₀ K) →ₗ[K] (Word d →₀ K) :=
        Finsupp.linearCombination K
          (fun w => Finsupp.single (fun j : Fin d => w j.castSucc) 1)
      let rawBoundary (d : ℕ) (w : Word (d + 1)) : Word d →₀ K :=
        let basis := Finsupp.single w (1 : K)
        let positions := List.finRange d
        ∑ i : Fin (d + 1),
          ((-1 : K) ^ (i.val + 1)) •
            (leftWall d ((positions.take i.val).reverse.foldl
                (fun c j => crossing d j c) basis) -
              rightWall d ((positions.drop i.val).foldl
                (fun c j => crossing d j c) basis))
      let project (keep : Mask) (d : ℕ) :
          (Word d →₀ K) →ₗ[K] Chains keep d :=
        Finsupp.linearCombination K (fun w =>
          if h : keep d w then Finsupp.single ⟨w, h⟩ 1 else 0)
      let boundary (keep : Mask) (d : ℕ) :
          Chains keep (d + 1) →ₗ[K] Chains keep d :=
        Finsupp.linearCombination K (fun w => project keep d (rawBoundary d w.val))
      let cycles (keep : Mask) : (d : ℕ) → Submodule K (Chains keep d) :=
        fun
        | 0 => ⊤
        | d + 1 => LinearMap.ker (boundary keep d)
      let homology (keep : Mask) (d : ℕ) : Type :=
        (cycles keep d) ⧸
          Submodule.comap (cycles keep d).subtype (LinearMap.range (boundary keep d))
      Nonempty
        (homology full degree ≃ₗ[K] (homology filtered degree × homology quotient degree))
