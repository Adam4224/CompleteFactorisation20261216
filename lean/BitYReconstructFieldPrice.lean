module

public import BitYReconstructFieldRun

@[expose] public section

/-! The price per source tick is polynomial in the binary sizes,
proposal and lookup allowances, and the answer multiplier. -/
namespace BitYReconstruct.Field
open BitYFeasible (Small)
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem small {S : Type} {w B N k K L U : S → ℕ} (b : Small w B)
    (n : Small w (fun s => (N s).size)) (v : Small w (fun s => (k s).size))
    (h : Small w K) (l : Small w L) (u : Small w U) :
    Small w (fun s => price (B s) (N s) (k s) (K s) (L s) (U s)) := by
  have c := Small.const (w:=w)
  have fee := (c 1000).mul ((b.add (c 1)).pow 2)
  have loop := ((c 80).mul b).add (c 100)
  have word := ((fee.add (c 300)).add loop).add (c 100)
  have atom := ((word.add ((c 2).mul fee)).add ((c 160).mul b)).add (c 550)
  have atoms := (atom.add loop).add (c 100)
  have combined := ((atoms.add ((c 3).mul word)).add ((c 7).mul (((c 30).mul b).add (c 50)))).add
    ((((c 10).mul fee).add ((c 240).mul b)).add (c 600))
  have products := (combined.add ((c 3).mul (((c 15).mul b).add (c 100)))).add (c 180)
  have arch := ((c 3).mul ((c 1000).mul ((v.add b).add (c 2)))).add (c 50)
  have dim := ((b.add n).add (l.add l)).add (c 1)
  have finalFee := (c 100).mul ((c 1000).mul ((dim.add (c 1)).pow 2))
  have lo := l.mul (((c 15).mul l).add (c 18))
  have mag := l.mul (((c 95).mul (l.add l)).add (c 70))
  have work := ((((lo.add mag).add ((c 68).mul (l.add (c 1)))).add ((c 15).mul b)).add finalFee).add (c 400)
  have entry := ((((c 2).mul h).add l).add work).add (c 300)
  exact (((entry.add arch).add products).add u).add ((c 2).mul (((c 15).mul b).add (c 18)))

theorem price_small : ∃ d, ∀ B N k K L U : ℕ,
    price B N k K L U ≤ (B+N.size+k.size+K+L+U+2)^d := by
  let w := fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    q.1+q.2.1.size+q.2.2.1.size+q.2.2.2.1+q.2.2.2.2.1+q.2.2.2.2.2
  have h := Small.scale (w:=w)
  obtain ⟨d,p⟩ := small (w:=w)
    (B:=fun q=>q.1) (N:=fun q=>q.2.1) (k:=fun q=>q.2.2.1)
    (K:=fun q=>q.2.2.2.1) (L:=fun q=>q.2.2.2.2.1) (U:=fun q=>q.2.2.2.2.2)
    (h.mono (fun q=>by unfold w; omega)) (h.mono (fun q=>by unfold w; omega))
    (h.mono (fun q=>by unfold w; omega)) (h.mono (fun q=>by unfold w; omega))
    (h.mono (fun q=>by unfold w; omega)) (h.mono (fun q=>by unfold w; omega))
  exact ⟨d,fun B N k K L U => p (B,N,k,K,L,U)⟩

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.price_small
