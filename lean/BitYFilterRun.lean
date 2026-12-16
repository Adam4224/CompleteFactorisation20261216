module

public import BitYFilterTests

@[expose] public section

noncomputable section
namespace BitYFilter
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx)
open BitYSeedBuild (put curry)
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000
variable {x y ρ : T} {i j : ℕ}
noncomputable def success := ((T.arg.mk T.nil.literal).lam.app ((index 4).mk ((index 3).mk ((index 1).mk (T.nil.literal.mk (T.nil.literal.mk (T.nil.literal.mk (T.nil.literal.mk (T.nil.literal.mk (T.nil.literal.mk (T.nil.literal.mk T.nil.literal)))))))))))
noncomputable def checks := branchT tests success T.nil.literal
noncomputable def go := checks.lam.app ((intDivCode.app (minus (index 1) (index 3))).app (coef (index 2)))
noncomputable def exec := branchT ((ltCode.app (num 0).literal).app (index 1)) go T.nil.literal
noncomputable def pair := YPrograms.code.KalaiPhysicalFilter.executePair

theorem code_eq : pair = curry 3 exec := rfl
theorem run {a w : ℕ} {r d : ℤ} (hp : 0<a) (ha : a.size < w) (hr : r.natAbs.size+r.natAbs.size < w)
    (hd : d.natAbs.size < w) (hw : 2+r.natAbs.size ≤ w)
    (u : Within x ρ (integer d) i) (v : Within y ρ (num a) j)
    {z : T} {k : ℕ} (l : Within z ρ (integer r) k) :
    ∃ out, Within (((pair.app x).app y).app z) ρ out (i+j+k+25*fee w) := by
  rw [code_eq]
  let e := put [integer d,num a,integer r] (curry 3 exec) ρ
  let f := push .nil go e
  let c := (r^2-d)/a
  let g := push (integer c) checks f
  have test := BitYPre.lt_apply (Within.literal (y:=num 0)) (idx 1 (num a) (env:=e) rfl)
  rw [decide_eq_true hp] at test
  have p := square (idx 1 (integer r) (env:=f) rfl)
  have t := divide (sub p (idx 3 (integer d) (env:=f) rfl)) (wrap (idx 2 (num a) (env:=f) rfl))
  have sq := square_le (r:=r) hr.le
  have sq' := square_le (r:=r) (w:=r.natAbs.size+r.natAbs.size) le_rfl
  have df : (r^2-d).natAbs.size ≤ w := (diff_size (r^2) d).trans (by omega)
  have hc : c.natAbs.size ≤ w := (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans df
  obtain ⟨b,H⟩ := tests_run (ρ:=g) ha.le hr.le hd.le hc (by omega) hp
    (idx 3 _ rfl) hw (idx 3 _ rfl) (idx 2 _ rfl) (idx 0 _ rfl) (idx 4 _ rfl)
  have finish : ∃ out, Within checks g out (20*fee w+200) := by
    cases b with
    | false => exact ⟨_, (branch_no (y:=success) (z:=T.nil.literal) H .literal).mono (by omega)⟩
    | true =>
      have win := within_eval% success at (push .nil success g) using []
      exact ⟨_,(branch_yes (z:=T.nil.literal) H win).mono (by omega)⟩
  obtain ⟨out,fin⟩ := finish
  have yes := branch_yes (y:=go) (z:=T.nil.literal) test (Within.app .lam t fin)
  have po := pow_le hr.le (by omega)
  have di := div_le df ha.le
  exact ⟨out,(Within.app (.app (.app .lam u .lam) v .lam) l yes).mono
    (by unfold fee at *; omega)⟩
end BitYFilter
#print axioms BitYFilter.run
