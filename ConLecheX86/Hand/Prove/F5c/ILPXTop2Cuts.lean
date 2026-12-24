import ConLecheX86.Hand.Lx.Sim
import ConLecheX86.Hand.Lx.Glue
import ConLecheX86.Hand.Lx.KeepC
import ConLecheX86.Hand.Lx.PoolImage
import ConLecheX86.Hand.Prove.F5c.ILPXCode2
import ConLecheX86.Hand.Lx.PoolIntern
import ConLecheX86.F2.Prove.F5c.ILPTopIdl
import ConLecheX86.F2.Prove.F5c.ILPTopWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32)
open ConLecheX86.Hand.Lx (LXArgs GXArgs ilpXC ilpXKC ilpGXC LxOK LxCells LxTCells LxPairs LxPairsG LxAcc oOvlN oLxBase
  keyW lxWordsN LHC poolBase tblWs poolWs PoolCells TblCells PoolGot NaP NaOK)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

def ilpXPC (V : Tables2) (p : Prop) : Contract (LXArgs V) :=
  { ilpXC V with
    post := fun x t s => ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
      ∃∗ ws' : List (BitVec 64), ∃∗ lxws' : List (BitVec 64),
      ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
        StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
        ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws' ∧ (p → LiveFrom 0 x.gen x.ws gen' ws')⌝ ∗
      (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws') }

theorem ilpXPC_true (V : Tables2) : ilpXPC V True = ilpXKC V := by
  simp only [ilpXPC, ilpXKC, true_imp_iff]

theorem ilpXPC_false (V : Tables2) : ilpXPC V False = ilpXC V := by
  simp only [ilpXPC, ilpXC, false_imp_iff, and_true]

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (x : LXArgs V) (t : MachineData) : Prop :=
  t.df = false ∧ (ilpXC V).args x t ∧ (ilpXC V).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers at `inst_lparams_x__idl` and `inst_lparams_x__walk`: the entry's, `rax` = the zero-extended `e`,
`hasLP e`, `S_OVL_N = 0`, and `r11` the name. (`r8 r9 r10` and the flags are free.) -/
def IdRegs (V : Tables2) (x : LXArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧
    s.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec) ∧
    x.st.hasLP t.regs.rcx.toBitVec.toNat = true ∧ x.ovl = 0#64 ∧ s.regs.r11 = t.regs.r11

def NpRegs (V : Tables2) (x : LXArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ TFacts V x t ∧
    x.st.hasLP t.regs.rcx.toBitVec.toNat = true ∧ x.ovl = 0#64 ∧
    ∃ j, j < x.n ∧ ¬ IdPair x.st x.L.ksL x.L.vsL j

/-- The memory past the walk's pushes without LX's base word and the pool: the table, the `S_OVL_N` cell,
`LPMem`'s parts with the stack area below the three pushed words, the return cell and the frame. -/
def NpFrame (V : Tables2) (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  TblCells x.lxb (tblWs x.lxws) ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ᵣ x.ovl) ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
      (x.L.cells ∗ (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
        (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
          (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
            (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R))))))))))))

/-- The memory past the walk's pushes with the pool's words `pws`: LX's base word, the pool, the rest (the pool
intern's form). -/
def NpMem (V : Tables2) (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (pws : List (BitVec 64)) :
    SepProp :=
  ConLecheX86.Hand.Lx.PoolIntern.pm t.regs.r14.toBitVec x.lxb pws (NpFrame V x R ra t)

inductive Cut | entry | idl (i : Nat) | walk | npold | nh | npnote (pws : List (BitVec 64)) (pa : Nat) | npok (pws : List (BitVec 64)) (pa : Nat) | npfull

def cuts (V : Tables2) (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "inst_lparams_x" | .idl _ => "inst_lparams_x__idl" | .walk => "inst_lparams_x__walk"
    | .npold => "inst_lparams_x__npold" | .nh => "inst_lparams_x__nh" | .npnote _ _ => "inst_lparams_x__npnote" | .npok _ _ => "inst_lparams_x__npok" | .npfull => "inst_lparams_x__npfull"
  pre
    | .entry => fun s => s = t ∧ TFacts V x t
    | .idl i => fun s => IdRegs V x t s ∧ s.regs.r8.toBitVec.toNat = i ∧ i ≤ x.n ∧
        ∀ j, j < i → IdPair x.st x.L.ksL x.L.vsL j
    | .walk => fun s => IdRegs V x t s ∧ ∃ j, j < x.n ∧ ¬ IdPair x.st x.L.ksL x.L.vsL j
    | .npold => fun s => NpRegs V x t s ∧ s.regs.r11 = t.regs.r11
    | .nh => fun s => NpRegs V x t s ∧ s.regs.rbp = t.regs.r11 ∧ s.regs.r9.toBitVec = 0#64
    | .npnote pws pa => fun s => NpRegs V x t s ∧ s.regs.rbp = t.regs.r11 ∧
        PoolGot (poolBase x.lxb) (poolWs x.lxws) pws x.n (x.L.ksL.take x.n) pa ∧ NaP x.nmOf (poolBase x.lxb) pws ∧
        s.regs.rbx.toBitVec = poolBase x.lxb + BitVec.ofNat 64 (4 * pa)
    | .npok pws pa => fun s => NpRegs V x t s ∧
        PoolGot (poolBase x.lxb) (poolWs x.lxws) pws x.n (x.L.ksL.take x.n) pa ∧ NaP x.nmOf (poolBase x.lxb) pws ∧
        s.regs.rbx.toBitVec = poolBase x.lxb + BitVec.ofNat 64 (4 * pa)
    | .npfull => fun s => NpRegs V x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ilpXC V).pre x t.noMem ∗ R))
    | .idl _ | .walk => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((ilpXC V).pre x t.noMem ∗ R))
    | .npold | .nh | .npfull => fun _ => SepProp.Satisfies (NpMem V x R ra t (poolWs x.lxws))
    | .npnote pws _ | .npok pws _ => fun _ => SepProp.Satisfies (NpMem V x R ra t pws)
  meas
    | .entry => fun _ => x.n + 7 | .idl i => fun _ => x.n + 6 - i | .walk => fun _ => 5 | .npold => fun _ => 4 | .nh => fun _ => 3
    | .npnote _ _ => fun _ => 2
    | .npok _ _ => fun _ => 1 | .npfull => fun _ => 1

theorem ilpXC_pre (V : Tables2) (x : LXArgs V) (t : MachineData) :
    (ilpXC V).pre x t.noMem = (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗
      LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗
      LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws) := rfl

omit [XHost] in
theorem lxCells_eq (S lxb : BitVec 64) (ws : List (BitVec 64)) :
    LxCells S lxb ws = (((S + oLxBase) ↦₆₄ lxb) ∗ (lxb ↦₆₄* ws)) := rfl

/-- The return of `inst_lparams_x`. -/
theorem top_retX {V : Tables2} {p : Prop} {x : LXArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' lxws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws' ∧ (p → LiveFrom 0 x.gen x.ws gen' ws'))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws') ∗ R)) :
    (ilpXPC V p).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right lxws'
      (SepProp.pure_intro hres))))))

/-- A give-up of a callee. -/
theorem top_exhX {V : Tables2} {p : Prop} {x : LXArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ilpXPC V p).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- The stack area below the entry: the two words under `r` split off. -/
theorem stack2 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    StackCells lo r = StackCells lo (r - 16#64) ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have hr := r.isLt
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  show memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 16#64).toNat - lo.toNat) ∗ _
  rw [e16]
  have e1 := memRegion_split lo (r.toNat - 16 - lo.toNat) 16 (by lia)
  rw [show r.toNat - 16 - lo.toNat + 16 = r.toNat - lo.toNat by lia] at e1
  rw [e1]
  have ea : lo + BitVec.ofNat 64 (r.toNat - 16 - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [ea]
  congr 1
  have e2 := memRegion_split (r - 16#64) 8 8 (by lia)
  rw [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show (16 : Nat) = 8 + 8 from rfl, e2]

omit [XHost] in
/-- The pin `r12` of the walk: `((vs - B - 16) >> 2) << 32 | n` is the key word of `us` and `n` when
`vs = B + 4 (us + 4)`. -/
theorem keyW_of {v r : BitVec 64} {us n : Nat} (hv : v.toNat = 4 * us) (hr : r.toNat = n) (hus : us < 2 ^ 32)
    (hn : n < 2 ^ 32) : ((v >>> 2) <<< 32) ||| r = keyW us n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hv, hr]
  have h1 : (4 * us) >>> 2 = us := by rw [Nat.shiftRight_eq_div_pow]; lia
  rw [h1]
  have h2 : us <<< 32 % 2 ^ 64 = us <<< 32 := by
    rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; lia
  rw [h2, ← Nat.shiftLeft_add_eq_or_of_lt hn, Nat.shiftLeft_eq]
  simp only [keyW, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by lia)]
  lia

theorem walk_mem_eq {V : Tables2} (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hlen : x.lxws.length = lxWordsN) (hfit : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) :
    ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((ilpXC V).pre x t.noMem ∗ R)) =
      ((((t.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ (poolBase x.lxb ↦₆₄* poolWs x.lxws)) ∗
        (TblCells x.lxb (tblWs x.lxws) ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ᵣ x.ovl) ∗
          (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
            (x.L.cells ∗ (LimitCell t.regs.r14.toBitVec x.lim ∗
              (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
                (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗ (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
                  (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
                    (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗
                      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)))))))))))))) := by
  rw [ilpXC_pre, lxCells_eq, lpMem_eq, ConLecheX86.Hand.Lx.lxCells_split _ hlen,
    ConLecheX86.Prove.F5c.ILPTop.stack4 hfit]
  simp only [oOvlN, oLxBase, TblCells, PoolCells]
  apply SepProp.Entails.antisymm <;> xent

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
