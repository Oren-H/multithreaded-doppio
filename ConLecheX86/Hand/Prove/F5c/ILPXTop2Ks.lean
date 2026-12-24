import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts
import ConLecheX86.Hand.Lx.Na
import ConLecheX86.Prove.F9.Words32RO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32 rdU32 rdW64RO rdBuf rd32buf u32Of_lt uloc_cases)
open ConLecheX86.Hand.Lx (LXArgs ilpXC LxOK LxPairs LxAcc oOvlN oLxBase lxWordsN poolBase tblWs poolWs PoolCells
  TblCells poolBytes)
open ConLecheX86.Hand.Lx.PoolIntern (PIA KsRd Facts)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

omit [XHost] in
theorem getD_take_lt {l : List Handle} {n i : Nat} (h : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

omit [XHost] in
/-- The offset of cell `q + i` from the list's base. -/
theorem ea_q (B w : BitVec 64) (q i : Nat) (hw : w.toNat = i) (h : 4 * (q + i) < 2 ^ 64) :
    (B + BitVec.ofNat 64 (4 * q) + w * 4#64 - B).toNat = 4 * (q + i) := by
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `ks[i]` in the arena. -/
theorem rd_arena {P F : SepProp} {B w : BitVec 64} {us : List (BitVec 32)} {L : List Handle} {q n i : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hrb : RdOK B (4 * us.length)) (hq : q + n ≤ us.length)
    (hus : us.length ≤ 2 ^ 32) (hi : i < n) (hw : w.toNat = i)
    (hkv : ∀ i, i < n → (us.getD (q + i) 0).toNat = L.getD i 0) :
    RdOK (B + BitVec.ofNat 64 (4 * q) + w * 4#64) 4 ∧
      MemRd (Satisfies P) (B + BitVec.ofNat 64 (4 * q) + w * 4#64) .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  have hea := ea_q B w q i hw (by omega)
  exact ⟨hrb.within (by rw [hea]; omega), rdU32 h hea (by omega) (hkv i hi)⟩

/-- `ks[i]` in a read-only word list (the caller's extra words, or a list of its own). -/
theorem rd_w64 {P F : SepProp} {B w : BitVec 64} {W : List (BitVec 64)} {L : List Handle} {q n i : Nat}
    (h : P ⊢ (B ↦₆₄ᵣ* W) ∗ F) (hrx : RdOK B (8 * W.length)) (hq : q + n ≤ 2 * W.length)
    (hB : B.toNat + 8 * W.length ≤ 2 ^ 64) (hi : i < n) (hw : w.toNat = i)
    (hkv : ∀ i, i < n → u32Of W (q + i) = L.getD i 0) :
    RdOK (B + BitVec.ofNat 64 (4 * q) + w * 4#64) 4 ∧
      MemRd (Satisfies P) (B + BitVec.ofNat 64 (4 * q) + w * 4#64) .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  have hea := ea_q B w q i hw (by omega)
  exact ⟨hrx.within (by rw [hea]; omega), rdW64RO h hea (by omega) (hkv i hi)⟩

/-- `ks[i]` in a caller's buffer. -/
theorem rd_buf {P F : SepProp} {a w : BitVec 64} {cs : List (BitVec 32)} {L : List Handle} {n i : Nat}
    (h : P ⊢ ConLecheX86.Prove.F9.pointsToWords32RO a cs ∗ F) (hra : RdOK a (4 * cs.length))
    (hq : n ≤ cs.length) (ha : a.toNat + 4 * cs.length ≤ 2 ^ 64) (hi : i < n) (hw : w.toNat = i)
    (hkv : ∀ i, i < n → (cs.getD i 0).toNat = L.getD i 0) :
    RdOK (a + w * 4#64) 4 ∧ MemRd (Satisfies P) (a + w * 4#64) .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  have hea : (a + w * 4#64 - a).toNat = 4 * i := by
    have := a.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  refine ⟨hra.within (by rw [hea]; omega), ?_⟩
  rw [ConLecheX86.Prove.F9.words32RO_splitB a w cs (by omega)] at h
  exact rdBuf (v := cs.getD w.toNat 0#32) (Entails.trans h (by xent)) (by rw [hw]; exact rd32buf (hkv i hi))

/-- The names' reads, in the four placements of the caller's list. -/
theorem ks_rd {V : Tables2} (x : LXArgs V) (R : SepProp) (ra : Int64) (t u : MachineData)
    (hdi : u.regs.rdi = t.regs.rdi) (hT : TFacts V x t) :
    KsRd ⟨u, x.lxb, poolWs x.lxws, x.n, x.L.ksL.take x.n, NpFrame V x R ra t⟩ := by
  intro Q i w hi hw
  change i < x.n at hi
  obtain ⟨-, ⟨⟨hok, -, hLok, -⟩, ⟨hks0, -⟩, -⟩, ⟨⟨hacc, -, hLacc, -⟩, -⟩, -⟩ := hT
  obtain ⟨-, hks, -, -, hxb⟩ := hLok
  have hlen2 := hok.arena.len
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hrb : RdOK t.regs.r15.toBitVec (4 * x.img.us.length) := hacc.2.1
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLacc.1
  have hkacc := hLacc.2.1
  simp only
  rw [getD_take_lt hi, hdi, hks0]
  simp only [NpFrame, StoreCells2, LPLists.cells]
  rcases uloc_cases x.L.ks with ⟨q, hksl⟩ | ⟨q, hksl⟩ | ⟨ka, kws, q, hksl⟩ | ⟨ka, kcs, hksl⟩
  ·
    rw [hksl] at hks ⊢
    simp only [ULoc.addr, ULoc.cells, ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks ⊢
    exact rd_arena (F := ?_) (by xent) hrb (by omega) (by omega) hi hw hks.2
  ·
    rw [hksl] at hks ⊢
    simp only [ULoc.addr, ULoc.cells, ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks ⊢
    exact rd_w64 (F := ?_) (by xent) hrx hks.1 hxb hi hw hks.2
  ·
    rw [hksl] at hks hkacc ⊢
    simp only [ULoc.addr, ULoc.cells, ULoc.acc, ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hkacc ⊢
    exact rd_w64 (F := ?_) (by xent) hkacc hks.1 hks.2.1 hi hw hks.2.2
  ·
    rw [hksl] at hks hkacc ⊢
    simp only [ULoc.addr, ULoc.cells, ULoc.acc, ConLecheX86.F2.Prove.F5c.ULoc.Holds] at hks hkacc ⊢
    exact rd_buf (F := ?_) (by xent) hkacc hks.1 hks.2.1 hi hw hks.2.2

omit [XHost] in
/-- The names are below `2^32`. -/
theorem ks_lt {us : List (BitVec 32)} {top : Nat} {xws : List (BitVec 64)} {n : Nat} {L : List Handle} {l : ULoc}
    (h : ConLecheX86.F2.Prove.F5c.ULoc.Holds us top xws n L l) : ∀ i, i < n → (L.take n).getD i 0 < 2 ^ 32 := by
  intro i hi
  rw [getD_take_lt hi]
  rcases uloc_cases l with ⟨q, hl⟩ | ⟨q, hl⟩ | ⟨ka, kws, q, hl⟩ | ⟨ka, kcs, hl⟩ <;>
    rw [hl] at h <;> simp only [ConLecheX86.F2.Prove.F5c.ULoc.Holds] at h
  · rw [← h.2 i hi]; exact BitVec.isLt _
  · rw [← h.2 i hi]; exact u32Of_lt _ _
  · rw [← h.2.2 i hi]; exact u32Of_lt _ _
  · rw [← h.2.2 i hi]; exact BitVec.isLt _

/-- The pool is writable. -/
theorem pool_wr {S lxb : BitVec 64} (h : LxAcc S lxb) : WrOK (poolBase lxb) poolBytes := by
  have e : (poolBase lxb - lxb).toNat = 16777216 := by
    rw [poolBase, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by decide)
  exact h.1.within (by rw [e]; decide)

theorem facts_nh {V : Tables2} (x : LXArgs V) (R : SepProp) (ra : Int64) (t u : MachineData)
    (hdi : u.regs.rdi = t.regs.rdi) (h14 : u.regs.r14 = t.regs.r14) (hT : TFacts V x t) (hov0 : x.ovl = 0#64)
    (hne : ∃ j, j < x.n ∧ ¬ IdPair x.st x.L.ksL x.L.vsL j) :
    Facts ⟨u, x.lxb, poolWs x.lxws, x.n, x.L.ksL.take x.n, NpFrame V x R ra t⟩ := by
  have hrd := ks_rd x R ra t u hdi hT
  obtain ⟨-, ⟨⟨-, -, hLok, -⟩, -, -, -, -, hlx, hlxb, hov, -⟩, ⟨-, hlxacc, -⟩, -⟩ := hT
  obtain ⟨hnm, hks, -, -, -⟩ := hLok
  have hp : LxPairs x := And.left ((hov hov0).resolve_right (fun h0 => by obtain ⟨j, hj, -⟩ := hne; omega))
  obtain ⟨-, -, -, -, h1n, hn32⟩ := hp
  have hparts := ConLecheX86.Hand.Lx.LxOK.parts hlx
  refine ⟨h1n, hn32, ?_, ks_lt hks, hparts.2.2.1, ?_, pool_wr hlxacc, hrd⟩
  · show (x.L.ksL.take x.n).length = x.n
    simp only [List.length_take]; omega
  · show RdOK (u.regs.r14.toBitVec + 3632#64) 8
    rw [h14]; exact hlxacc.2.1

/-- The registers the pool intern keeps. -/
theorem npRegs_kept {V : Tables2} {x : LXArgs V} {t u s : MachineData} (h : NpRegs V x t u)
    (hk : ConLecheX86.Hand.Lx.PoolIntern.Kept u s) : NpRegs V x t s := by
  obtain ⟨hdi, hsi, hdx, hcx, hsp, -, h12, h13, h14, h15, -, hdf⟩ := hk
  obtain ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, rest⟩ := h
  exact ⟨by rw [hsp]; exact h1, hdi.trans h2, hsi.trans h3, hdx.trans h4, hcx.trans h5, h12.trans h7, h13.trans h8, h14.trans h9, h15.trans h10, hdf.trans h11, rest⟩

theorem r_nh {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .nh := by
  intro s hpre m hmem
  obtain ⟨hnp, hbp, hr9⟩ := hpre
  have hnp' := hnp
  obtain ⟨-, hdi, -, hdx, -, -, -, h14, -, -, hT, -, hov0, hne⟩ := hnp'
  obtain ⟨-, ⟨-, ⟨-, -, hn⟩, -, -, -, -, -, -, hna⟩, -⟩ := id hT
  refine ConLecheX86.Hand.Lx.PoolIntern.pool_intern_runs hk
    ⟨{ s with dmem := m }, x.lxb, poolWs x.lxws, x.n, x.L.ksL.take x.n, NpFrame V x R ra t⟩
    (facts_nh x R ra t _ hdi h14 hT hov0 hne) hr9 (by show s.regs.rdx.toBitVec.toNat = x.n; rw [hdx]; exact hn)
    (by show Satisfies (ConLecheX86.Hand.Lx.PoolIntern.pm s.regs.r14.toBitVec _ _ _) m; rw [h14]; exact hmem)
    ?_ ?_
  · intro s' pws' pa hgot hfar hrbx hkp hm
    have hna' : ConLecheX86.Hand.Lx.NaP x.nmOf (poolBase x.lxb) pws' :=
      ConLecheX86.Hand.Lx.NaP.pool hna hgot.1 (fun j hj => hfar j (Nat.mul_le_mul_left 8 hj))
    refine Runs.done (Or.inr ⟨.npnote pws' pa, by simp only [Cuts.addr, cuts], ⟨⟨npRegs_kept hnp hkp, hkp.2.2.2.2.2.1.trans hbp, hgot, hna', hrbx⟩, ?_⟩,
      by show 2 < 3; decide⟩)
    show Satisfies (NpMem V x R ra t pws') s'.dmem
    simp only [NpMem]
    rw [← h14]
    exact hm
  · intro s' hkp hm
    refine Runs.done (Or.inr ⟨.npfull, by simp only [Cuts.addr, cuts], ⟨npRegs_kept hnp hkp, ?_⟩,
      by show 1 < 3; decide⟩)
    show Satisfies (NpMem V x R ra t (poolWs x.lxws)) s'.dmem
    simp only [NpMem]
    rw [← h14]
    exact hm

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
