module

public import BitYProbeCountTicket
public import BitYMetadata

@[expose] public section

/-! Every realized finite-domain reader has a uniform finite cost
over that domain. This is needed for the unrestricted correctness rule.
The quantitative rule instead retains the actual reader receipts. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible
open NativeProbeLiteralProposal (Tape wordSize)
open NativeProbeLazyRoots (Address)
set_option maxRecDepth 15000

theorem finOracle {d m : ℕ} {f : Fin d → Fin m} {code : T}
    (h : Arrow (RF d) (fun _ => RF m) f code) :
    ∃ K, ∀ i, Call code (num i.val) (num (f i).val) K := by
  have each (i : Fin d) : ∃ k, Call code (num i.val) (num (f i).val) k := by
    obtain ⟨_,he,rfl⟩ := h i _ rfl
    exact BitYBird.call_exists he
  choose k hk using each
  exact ⟨Finset.univ.sup k,fun i => (hk i).mono (Finset.le_sup (f:=k) (Finset.mem_univ i))⟩

theorem tapeOracle {x d b : ℕ} {t : Tape x d b} {v : T} (h : RTape x d b t v) :
    ∃ K, TapeCalls t v K := by
  classical
  obtain ⟨_,_,rfl,rfl,i,r,rfl,hi,hr⟩ := h
  obtain ⟨c,ic⟩ := finOracle hi
  have each (a : Address d b d) :
      ∃ (f : T) (k : ℕ), Call r (addrTree a) f k ∧
        ∀ j, Call f (num j.val) (num (t.2.2 a j).val) k := by
    obtain ⟨f,he,hf⟩ := hr a _ (addr_rel a)
    obtain ⟨u,hu⟩ := BitYBird.call_exists he
    obtain ⟨z,hz⟩ := finOracle hf
    exact ⟨f,u+z,hu.mono (by omega),fun j => (hz j).mono (by omega)⟩
  choose f k get lookup using each
  refine ⟨c + Finset.univ.sup k, i, r, rfl, fun j => (ic j).mono (by omega),?_⟩
  intro a
  have cap := Finset.le_sup (f:=k) (Finset.mem_univ a)
  exact ⟨_,(get a).mono (by omega),fun j => (lookup a j).mono (by omega)⟩

end BitYProbeCount
#print axioms BitYProbeCount.tapeOracle
