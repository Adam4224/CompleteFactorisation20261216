module

public import BitYLocalChild

@[expose] public section

/-! Cost of the installed flatMap on a single level of the binary
tree. Here each recursive traversal of the outer list is linear.
Each visited list in the append has at most two entries. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t ρ η : T} {i j k l : ℕ} {bits : List Bool}
namespace Two
open KalaiBinaryRoots (children roots mem_roots)
open BitYCarried (vec append_run previous binary_bound)
variable {xs : List ℕ} {r : ℕ}
namespace Flatten
variable {ys : List (List ℕ)}

def rows (ys : List (List ℕ)) := ys.foldr (fun l t => T.pair (vec l) t) T.nil

noncomputable def body :=
  (((((((BitYChoices.listCases.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    (((index 2).app (index 1)).app (index 0)).lam.lam).lam.lam.lam.app (index 1)).app
    T.nil.literal.lam.lam).app (((listAppendBody.lam.app (T.outer.fst.mk T.arg)).lam.lam.app
      (index 2)).app ((T.arg.app T.nil.literal).lam.app (index 0))).lam.lam.lam).app (index 0))
noncomputable def call :=
  ((BitYDelayed.call tail).lam.lam.app (index 0)).app body.lam.lam
noncomputable def step := call.lam.app ((fsMap.app (index 1)).app (index 0))
noncomputable def code := step.lam.lam

theorem loop (ρ η : T) (h : ∀ y ∈ ys, y.length ≤ 2) :
    Call (delay tail (rows ys) (.pair body.lam ρ) η) .nil (vec ys.flatten)
      (ys.length*450+250) := by
  induction ys with
  | nil =>
    let v := put [.nil,.nil] body.lam.lam ρ
    have z := within_eval% body at v using []
    have s := head (BitYDelayCost.stop tail (.pair body.lam ρ) η) (Call.body Within.lam) (Call.body z)
    exact s.mono (by decide)
  | cons y ys ih =>
    have k := h y (by simp)
    have v := ih (fun x hx => h x (by simp [hx]))
    let d := delay tail (rows ys) (.pair body.lam ρ) η
    let e := put [rows (y::ys),d] body.lam.lam ρ
    have a := BitYDelayCost.list (vec y) (rows ys) (.pair body.lam ρ) η
    have z := within_eval% body at e using [BitYCarried.append_body y ys.flatten, previous v]
    rw [List.length_cons,List.flatten_cons]
    exact (head a (Call.body Within.lam) (Call.body z)).mono (by omega)

theorem run (h : ∀ y ∈ ys, y.length ≤ 2) (ρ : T) :
    Within call (push (rows ys) call ρ) (vec ys.flatten) (ys.length*450+300) := by
  let e := push (rows ys) call ρ
  have z := loop e (closure tail (rows ys) e) h
  have a := BitYCarried.enter z (idx 0 (rows ys) (env:=e) rfl) Within.lam
  exact a.mono (by omega)

theorem vec_eq (xs : List ℕ) :
    vec xs = xs.foldr (fun i r => T.pair (num i) r) .nil := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [vec,List.foldr_cons,ih]

theorem bind (f : ℕ → List ℕ) (h : ∀ x ∈ xs, (f x).length ≤ 2)
    (v : Within x ρ g i) (u : Within y ρ (vec xs) j)
    (k : ∀ x ∈ xs, Call g (num x) (vec (f x)) K) :
    Within ((code.app x).app y) ρ (vec (xs.flatMap f))
      (i+j+xs.length*(K+500)+400) := by
  let e := put [g,vec xs] code ρ
  have a := idx 1 g (env:=e) rfl
  have b := idx 0 (vec xs) (env:=e) rfl
  rw [vec_eq xs] at b
  have z := BitYPre.map_counted f num vec xs a b k
  have l := run (ys:=xs.map f) (by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    exact h _ hm) e
  rw [List.length_map] at l
  rw [List.flatMap_def]
  exact (Within.app (.app .lam v .lam) u (.app .lam z l)).mono (by simp only [Nat.mul_add]; omega)

end Flatten
end Two
end BitYLocal
#print axioms BitYLocal.Two.Flatten.bind
