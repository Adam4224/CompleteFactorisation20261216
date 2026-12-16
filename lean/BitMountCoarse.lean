module

public import BitMountTraffic
public import BitMountPrepare

@[expose] public section

/-! Astra 6.2. The complete dictionary, searches, incidence lists and
cached visit count fit one quadratic preparation price. Only occurrences
of returned flags contribute to the dictionary dimension. -/
namespace BitMountCoarse
open BitMountCompact
set_option autoImplicit false
set_option maxHeartbeats 2400000

def budget (m entries keys visits edges k : ℕ) :=
  (3*entries+6*m+1+BitMountColumns.bill entries k)+
    (searchBill m keys visits k+4*m)+(13*edges+21*m+4*keys+10)

theorem coarse (m E n v e k T : ℕ) (ht : 1≤T) (hm : m≤T) (hg : E≤T) (hn : n≤T)
    (hv : v≤T) (he : e≤T) : budget m E n v e k≤4096*(k+1)*(T+1)^2 := by
  have height : E.size≤T := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := E))).trans hg
  have depth : Nat.clog 2 (n+1)≤T := (BitMountForward.depth_bound n).trans
    ((Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))).trans hn)
  have one : max 1 E≤T := max_le ht hg
  let upper := (3*T+6*T+1+(T*(T+1)*(2*k+2+32)+4*(T+1)+(T*(2*k+9)+5)))+
    ((T*(k+4)+1+4*(T+1))+(T*(k+16*T+8)+T+4*T)+8*(T+T+T+1)+4*T)+
      (13*T+21*T+4*T+10)
  calc
    _ ≤ upper := by
      dsimp only [budget,BitMountColumns.bill,BitMountSort.budget,searchBill,upper]
      gcongr
    _ ≤ _ := by
      dsimp only [upper]
      nlinarith only [Nat.zero_le T,Nat.zero_le k,Nat.zero_le (k*T),
        Nat.zero_le (T*T),Nat.zero_le (k*T*T)]

theorem actual {α : Type} (code : α→ℕ) (xs : List (List α)) (k : ℕ) :
    let n := (LatePublicSparseErasure.keys code xs).length
    let e := (SparseSequentialProducts.edges (LatePublicSparseErasure.supports code xs xs.length)).length
    budget xs.length xs.flatten.length n (BitMountForward.visits xs.toArray xs.length) e k≤
      4096*(k+1)*(xs.length+xs.flatten.length+1+1)^2 := by
  intro n e
  have keys := BitMountTraffic.key_count code xs
  have edges := BitMountTraffic.edge_count code xs
  rw [BitMountTraffic.visits]
  have small : xs.flatten.length ≤ xs.length + xs.flatten.length + 1 := by omega
  exact coarse _ _ _ _ _ _ _ (by omega) (by omega) small (keys.trans small) small (edges.trans small)

end BitMountCoarse
set_option linter.hashCommand false in
#print axioms BitMountCoarse.actual
