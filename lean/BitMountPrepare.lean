module

public import BitMountCompact
public import BitMountTranspose
public import BitSparseLiveReserve

@[expose] public section

/-! Astra 6.2. Mount a compressed forward table and cache its two-sided
incidence count with one pass over its rows. -/
namespace BitMountPrepare
open BitSparsePaidFold
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparseLiveReserve (Mounted)
set_option autoImplicit false
set_option maxHeartbeats 3300000

def counts {m c : ℕ} (rows : Table m (List (Fin c))) (is : List (Fin m)) :
    Paid (BitMountTranspose.count rows is) (3*BitMountTranspose.count rows is+7*is.length+1) :=
  match is with
  | [] => by simpa [BitMountTranspose.count] using charge 0 1
  | i::tl => by
    let n := (rows.get i).length
    let q := counts rows tl
    refine ⟨n+q.value,3*n+q.work+7,?_,?_⟩
    · simpa only [BitMountTranspose.count,List.map_cons,List.sum_cons,n] using congrArg (n+·) q.agrees
    · have h := q.fits
      simp only [BitMountTranspose.count,List.map_cons,List.sum_cons,List.length_cons,n] at *
      omega

def orient {m c : ℕ} (f : Table m (List (Fin c))) : Mounted m c :=
  let b := SparseSupportTranspose.columns f.get
  ⟨f,b,2*(edges f.get).length,by
    have h := (BitSparsePublic.oriented_lengths f.get).2
    rw [BitSparsePublic.edges_length_sum f.get,h]; omega⟩

def prepare {m c : ℕ} (f : Table m (List (Fin c))) :
    Paid (orient f) (13*(edges f.get).length+21*m+4*c+10) := by
  let b := BitMountTranspose.columns f
  let n := counts f (List.finRange m)
  have hn : n.value=(edges f.get).length := n.agrees.trans (SparseSequentialProducts.edges_length f.get).symm
  let mounted : Mounted m c := ⟨f,b.value,2*n.value,by
    rw [hn,b.agrees]; exact (orient f).counted⟩
  refine ⟨mounted,b.work+n.work+4*m+5,?_,?_⟩
  · simp only [mounted,orient,b.agrees,hn]
  · have hb := b.fits
    have hc := n.fits
    simp only [BitMountTranspose.count,List.length_finRange,←SparseSequentialProducts.edges_length] at hc
    change n.work≤3*(edges f.get).length+7*m+1 at hc
    omega

theorem reference {m c : ℕ} (rs : Fin m→List (Fin c)) :
    orient (BitSparseIndexed.tabulate rs)=BitSparseLiveReserve.fromSupports rs := by
  dsimp only [orient,BitSparseLiveReserve.fromSupports]
  congr 1
  rw [←SparseSequentialProducts.edges_length,←SparseSequentialProducts.edges_length]
  let f := BitSparseIndexed.tabulate rs
  change 2*(edges f.get).length=(edges f.get).length+(edges (SparseSupportTranspose.columns f.get).get).length
  have h : (edges (SparseSupportTranspose.columns f.get).get).length=(edges f.get).length :=
    (BitSparsePublic.oriented_lengths f.get).2.trans (BitSparsePublic.edges_length_sum f.get).symm
  rw [h,two_mul]

end BitMountPrepare
set_option linter.hashCommand false in
#print axioms BitMountPrepare.prepare
