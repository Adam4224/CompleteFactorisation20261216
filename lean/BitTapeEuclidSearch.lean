module

public import BitTapeEuclidBody

@[expose] public section

/-! The fuel parameter is for induction on the reference computation.
The physical loop has no fuel input. It tests the true remainder degree
and stops at the first successful test. -/
namespace BitTape.Euclid
open SparseRecoveryCodec (Code PolyTape degree? natDegree plus times)
open SparseRecoveryEuclid (trim Row first second)
open SparseRecoveryDivision (divide)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Degree (tally peak)
open BitTape.Field (word poly literal)
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 12288
variable {k : ℕ}

open SparseRecoveryCodec (interpret)
open BitSparseRecovery (fits reachedRows)
open SparseRecoveryTrace (shifts steps_native literal_quotient_width)
open SparseRecoveryEuclid (run)
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

def search := body.loop .flag

variable (s : Seed k) {m w : ℕ}

def widthOK (s : Seed k) (w m n : ℕ) (x y : ERow k) : Prop :=
  ∀ z∈reachedRows (seedWord s) m n x y, fits w w z

def searchPrice (k w n total : ℕ) := (n+total)*unitPrice k w + 1

theorem stop_run (x y : ERow k) (stop : natDegree y.rem < m) (n t : ℕ) :
    search.Exec (bank (live s m x y)) (bank (rows s m x y)) (searchPrice k w n t) := by
  have eq : live s m x y=rows s m x y := by simp [live,Gate.flag,stop,rows,frame]
  rw [eq]
  exact (Block.exit body (i:=.flag) (m:=bank (rows s m x y)) rfl).mono (by unfold searchPrice; omega)

theorem search_run (pos : 0<k) (mp : 0<m) (small : m≤w) (n : ℕ) (x y z : ERow k)
    (ord : (interpret s y.rem).degree < (interpret s x.rem).degree)
    (ok : widthOK s w m n x y) (ty : trim y.den=y.den)
    (hit : run (seedWord s) m n x y = some z) :
    fits w w z ∧ trim z.den=z.den ∧ ∃ a, fits w w a ∧
      search.Exec (bank (live s m x y)) (bank (rows s m a z))
        (searchPrice k w n (shifts (seedWord s) m n x y).sum) := by
  induction n generalizing x y with
  | zero =>
    have hx := ok x (by simp [reachedRows])
    have hy := ok y (by simp [reachedRows])
    rw [run] at hit
    split at hit
    · rename_i stop
      cases hit
      exact ⟨hy,ty,x,hx,stop_run s x z stop _ _⟩
    · contradiction
  | succ n ih =>
    by_cases stop : natDegree y.rem < m
    · have hx := ok x (by simp [reachedRows,stop])
      have hy := ok y (by simp [reachedRows,stop])
      rw [run,ite_eq_left stop] at hit
      cases hit
      exact ⟨hy,ty,x,hx,stop_run s x z stop _ _⟩
    let f := seedWord s
    let v := next f x y
    let q := (divide f x.rem y.rem).1
    let tail := (shifts f m n y v).sum
    have hx := ok x (by simp [reachedRows,stop])
    have ok' : widthOK s w m n y v := by
      intro a h
      apply ok
      rw [reachedRows,ite_eq_right stop]
      exact List.mem_cons_of_mem _ h
    have hy : fits w w y := by
      apply ok'
      cases n <;> simp [reachedRows]; split <;> simp
    have nz := (divisor s mp stop ord).1
    have tv : trim v.den=v.den := trim_idem _
    rw [run,ite_eq_right stop] at hit
    obtain ⟨hz,tz,a,ha,g⟩ := ih y v (descent s pos x y nz) ok' tv hit
    refine ⟨hz,tz,a,ha,?_⟩
    have mark : bank (live s m x y) .flag ≠ [] := by simp [live,bank,Gate.flag,stop]
    have eq : (shifts f m (n+1) x y).sum=q.length+tail := by
      rw [shifts,ite_eq_right stop,List.sum_cons,steps_native s nz ord]
      unfold q f
      rw [literal_quotient_width s nz ord]
    obtain ⟨h,b⟩ := body_run s pos mp small x y stop ord hx hy
    apply (h.iter mark g).mono
    rw [eq]
    change _ + 2 + searchPrice k w n tail ≤ _
    apply (Nat.add_le_add_right b _).trans
    unfold searchPrice q f
    exact le_of_eq (by ring)

end BitTape.Euclid
#print axioms BitTape.Euclid.search_run
