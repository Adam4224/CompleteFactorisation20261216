module

public import ReachedProductMeanDraft
public import KalaiCompositeRow

@[expose] public section

/-! Astra 6.2. Exchange the paired per-request class and source books
for the independent source array followed by the original class array.
The unused book at the shared class draw has total mass one. -/
noncomputable section
namespace ReachedOrderedBooks
open ReachedProductMeanDraft KalaiCompositeRow KalaiClassLaw
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def rearrange {X Y C : Type*} {n : ℕ} (e : X≃Y) :
    (Fin (n+1)→X×C)≃(((Fin n→C)×(Fin (n+1)→Y))×C) where
  toFun t:=(((fun j=>(t j.succ).2),fun i=>e (t i).1),(t 0).2)
  invFun z:=fun i=>(e.symm (z.1.2 i),Fin.cases z.2 z.1.1 i)
  left_inv t:=by funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp
  right_inv z:=by
    obtain ⟨⟨book,classes⟩,unused⟩:=z
    simp

theorem original {u v n : ℕ} [Fact (2<u)] [Fact (2<v)] {C : Type*} [Fintype C] [Nonempty C]
    (pay : (Fin n→C)→(Fin (n+1)→Classes u v)→ℝ) :
    avg (fun t : Fin (n+1)→Reduced (u*v)×C =>pay (fun j=>(t j.succ).2)
      (fun i=>classEquiv (t i).1))=avg (fun book=>avg (pay book)) := by
  let e:=rearrange (C:=C) (n:=n) (classEquiv (u:=u) (v:=v))
  let outer:=fun z : (Fin n→C)×(Fin (n+1)→Classes u v)=>pay z.1 z.2
  exact (avg_equiv e (fun z=>outer z.1)).trans ((avg_fst outer).trans (avg_prod pay))

end ReachedOrderedBooks
set_option linter.hashCommand false in
#print axioms ReachedOrderedBooks.original
