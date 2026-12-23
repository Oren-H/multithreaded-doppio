import ConLecheX86.F2.Prove.F1.ApplyBI
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.Prove.F1.PaBVar
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdImg IdCells IdAcc any_absorb drop3)

namespace ConLecheX86.F2.Prove.F1.PaByteVal

def code : Program := ⸨prog|
pa_byteval:
  movq 1064(%r14), %rax
  cmpq %rax, %rdi
  jne cl_decline
  cmpq 1072(%r14), %rdi
  jae cl_decline
  movq %rsi, %rdi
  movq %rdx, %rsi
  subq $8, %rsp
  callq st_intern_str
  movl %eax, %edi
  callq st_mk_bytelit
  addq $8, %rsp
  movq 1064(%r14), %rcx
  movq 1040(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  addq $1, %rcx
  movq %rcx, 1064(%r14)
  retq⸩

def regs : ExprRec → MachineData → Prop
  | .byteArrayVal b, t => t.regs.rdx.toBitVec.toNat = (b.data.toList.map UInt8.toBitVec).length
  | _, _ => False

def ByteEntry (entry : PState → Nat → ExprRec → Except Exit PState) : Prop :=
  ∀ {p : PState} {i : Nat} {b : ByteArray} {hb h : Handle} {st1 st2 : Store}, i = p.exprs.size → i < 2 ^ 32 →
    p.st.internBC2 b = some (hb, st1) → st1.mkByteLit2 hb = some (h, st2) →
    entry p i (.byteArrayVal b) = .ok { p with st := st2, exprs := p.exprs.push h }

/-- The id maps keep their three places and their size. -/
structure MapsKept (a b : IdImg) : Prop where
  nm : b.nm.base = a.nm.base
  lv : b.lv.base = a.lv.base
  ex : b.ex.base = a.ex.base
  cap : b.cap = a.cap

/-- A handle with bytes is below `2 ^ 32`. -/
theorem lt32_of_decodeB {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeB h).isSome) : h < 2 ^ 32 := by
  cases hn : st.node? h with
  | none => simp [Store.decodeB, Store.viewB?, hn] at hd
  | some v => exact lt32_of_node hok hn

theorem litResOK_intern2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.intern2 v = some (h, st')) : LitResOK st' lr := by
  have e : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  unfold LitResOK at hl ⊢
  rw [e.1, e.2]; exact hl

theorem litResOK_internC2 {st st' : Store} {v : Node} {h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.internC2 v = some (h, st')) : LitResOK st' lr := by
  have e : st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
    rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ <;>
      exact ⟨rfl, rfl⟩
  unfold LitResOK at hl ⊢
  rw [e.1, e.2]; exact hl

variable [XHost]

/-- The caller's cells: the bytes at `rsi` and the word `S_LIT_RES`. -/
def buf (lr : BitVec 64) : ExprRec → MachineData → SepProp
  | .byteArrayVal b, t => (t.regs.rsi.toBitVec ↦ᵣ (b.data.toList.map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr
  | _, _ => emp

/-- The bytes are readable. -/
def bufAcc : ExprRec → MachineData → Prop
  | .byteArrayVal b, t => RdOK t.regs.rsi.toBitVec (b.data.toList.map UInt8.toBitVec).length
  | _, _ => True

/-- The contract of `pa_byteval` for the parse step `entry`, with the word `lr` at `S_LIT_RES`. -/
def byteC (V : Tables2) (entry : PState → Nat → ExprRec → Except Exit PState) (lr : BitVec 64) :
    Contract (Args V ExprRec) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    (V.cells t.regs.r14.toBitVec x.vi ∗ (IdCells t.regs.r14.toBitVec x.ids ∗ buf lr x.r t))
  args x t := ImgOK x.p x.img x.ids ∧ V.ok x.p.st x.img x.vi ∧ t.regs.rdi.toBitVec.toNat = x.i ∧ regs x.r t ∧
    LitResOK x.p.st lr
  post x t _ := ∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids' : IdImg,
    ⌜entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      LitResOK p'.st lr ∧ MapsKept x.ids ids'⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ buf lr x.r t)))
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    IdAcc x.ids ∧ bufAcc x.r t

variable {V : Tables2} {entry : PState → Nat → ExprRec → Except Exit PState} {lr : BitVec 64}

theorem byte_end {d : Nat} {x : Args V ExprRec} {F : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : ConLecheX86.Prove.F1.GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (byteC V entry lr).Outcome d x F ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

theorem byte_ret {d : Nat} (hd : d ≤ 2 ^ 64) {x : Args V ExprRec} {F : SepProp} {ra : Int64} {t st : MachineData}
    (p' : PState) (img' : StoreImg2) (vi' : V.Img) (ids' : IdImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : entry x.p x.i x.r = .ok p' ∧ ImgOK p' img' ids' ∧ V.ok p'.st img' vi' ∧ Grow2 x.img img' ∧
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∧ V.acc t.regs.r14.toBitVec vi' ∧ IdAcc ids' ∧
      LitResOK p'.st lr ∧ MapsKept x.ids ids')
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
        (V.cells t.regs.r14.toBitVec vi' ∗ (IdCells t.regs.r14.toBitVec ids' ∗ buf lr x.r t.noMem))) ∗ F)) :
    (byteC V entry lr).Outcome d x F ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right ids' (SepProp.pure_intro hres))))

omit [XHost] in
theorem regs_byte {r : ExprRec} {t : MachineData} (h : regs r t) : ∃ b, r = .byteArrayVal b := by
  cases r <;> simp only [regs] at h
  exact ⟨_, rfl⟩

inductive Cut | entry

def cuts (V : Tables2) (entry : PState → Nat → ExprRec → Except Exit PState) (lr : BitVec 64) (dg : Nat) (x : Args V ExprRec) (xs : ByteArray) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_byteval"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsi = t.regs.rsi ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (byteC V entry lr).args x s ∧ (byteC V entry lr).acc x s ∧
        StackAt (dg + 16) s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          (IdCells t.regs.r14.toBitVec x.ids ∗ ((s.regs.rsi.toBitVec ↦ᵣ (xs.data.toList.map UInt8.toBitVec)) ∗
            LitCell t.regs.r14.toBitVec lr)))) ∗ R))
  meas
    | .entry => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (entry : PState → Nat → ExprRec → Except Exit PState)
    (hentry : ByteEntry entry) (lr : BitVec 64) (dg : Nat)
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ b : ByteArray, (internBytesVC V b).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (mkByteLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_bytelit"))
    (x : Args V ExprRec) {xs : ByteArray} (hx : x.r = .byteArrayVal xs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts V entry lr dg x xs R ra t).Region ((byteC V entry lr).Outcome (dg + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrsi, hal, ⟨hok, hvok, hdi, hrg, hinv⟩, ⟨hsa, hva, hia, hba⟩, hstk⟩ := hpre
  have hrR : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret (t := s) hstk (by omega)
  have hS := hsa.state
  have hNm := hia.1
  have hLv := hia.2.1
  have hEx := hia.2.2
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [hx] at hrg hba
  simp only [regs] at hrg
  simp only [bufAcc] at hba
  simp only [byteC, IdCells]
  rw [← h14, ← h15]
  have hlen := hok.ex.len
  have hle := hok.ex.le
  have hcap := hok.cap
  have hsz := hok.ex.size
  xrun hk
  rotate_left 2
  rename_i hne hcp
  rw [ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg] at *
  xcallHe (hin xs) with (⟨x.p.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [internBytesVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    rw [e1]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hacc => exact ⟨hsa, hva, hba⟩
  case hstk =>
    show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
  case hargs =>
    exact ⟨hok.st, hvok, hrg⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (byte_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
      (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
      (any_absorb (any_absorb (any_absorb hm')))))
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
    simp only [afterCall] at hmk1
    obtain ⟨-, hX1, hdecS⟩ := ConLecheX86.Link.internBC2_spec hok.st.wf hmk1
    have hdecS' : (st1.decodeB s1.regs.rax.toBitVec.toNat).isSome := by rw [hdecS]; rfl
    have hs32 := lt32_of_decodeB hok1 hdecS'
    have hr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
        s1.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt (by omega)]
    have hinv1 : LitResOK st1 lr := litResOK_internC2 hinv hmk1
    xrun hk
    xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
    case hd => omega
    case hmem =>
      simp only [mkByteLitVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      have e1 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      rw [e1]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
    case hdf => rfl
    case hacc => exact ⟨StoreAcc2.of_grow hsa hgr1, hva1, trivial⟩
    case hstk =>
      show StackAt dg (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
      exact ConLecheX86.Prove.F1.Apply.StackAt.call16 hstk (by omega)
    case hargs =>
      refine ⟨hok1, hvok1, hinv1, ?_⟩
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      rw [hr1]
      exact hdecS'
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (byte_end (Or.inr (Or.inr hends.1)) (hends.2.2.1.trans h14)
        (hends.2.2.2.1.trans h15) hends.2.2.2.2.1 (ConLecheX86.Prove.F1.Apply.Kept.trans' hkept hends.2.2.2.2.2)
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s' _
      refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
      obtain ⟨hmk2, hok', hvok', hva', hgr2, -⟩ := hφ
      simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
      rw [hr1] at hmk2
      have hnc : x.ids.ne < x.ids.cap := by
        rw [hne] at hcp
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcp
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcp
        exact hcp
      xrun hk
      xend
      have hie : x.i = x.p.exprs.size := by
        rw [← hdi, hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsz]
      obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.1 hdecS'
      obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkByteLit2_spec hok1.wf hsx hmk2
      have hdec' : (st'.decodeE s'.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
      have h32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok' hdec').2.2
      have hv : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h32]
      have hgr := grow_trans hgr1 hgr2
      have hinv2 : LitResOK st' lr := litResOK_intern2 hinv1 hmk2
      have hbuf : buf lr x.r t.noMem =
          ((s.regs.rsi.toBitVec ↦ᵣ (xs.data.toList.map UInt8.toBitVec)) ∗ LitCell s.regs.r14.toBitVec lr) := by
        rw [hx, hrsi, h14]; rfl
      refine byte_ret (by omega) { x.p with st := st', exprs := x.p.exprs.push s'.regs.rax.toBitVec.toNat } img'
        vi'
        { x.ids with ex := ⟨x.ids.ex.base, x.ids.ex.cells.set x.ids.ne (BitVec.setWidth 32 s'.regs.rax.toBitVec)⟩,
                     ne := x.ids.ne + 1 }
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, ImgOK.pushE hok (hX1.trans hX2) hok' hdec' hnc hv, hvok', hgr,
          by rw [← h14, ← h15]; exact StoreAcc2.of_grow hsa hgr, by rw [← h14]; exact hva', hia, hinv2, ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      · rw [hx]
        exact hentry hie (by omega) hmk1 hmk2
      · show m ⊨ _
        have i4 : (BitVec.ofNat 64 x.ids.ne * 4#64).toNat / 4 = x.ids.ne := by
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have i1 : BitVec.ofNat 64 x.ids.ne + 1#64 = BitVec.ofNat 64 (x.ids.ne + 1) := by
          rw [BitVec.ofNat_add]
        rw [i4, i1] at hm
        rw [hbuf, ← hsp, ← h14, ← h15, ConLecheX86.Prove.F1.PaBVar.grant_pad_call _ _ hdg]
        simp only [IdCells]
        refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
        xsep hm
  all_goals
    xend
    exact byte_end (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      h14 h15 hdf hkept (drop3 hm)

/-- **`pa_byteval` meets its contract** on every host that holds its code, at every placement `k`, for every parse step
`entry` with the `byteArrayVal` arm, when the code at `st_intern_str` meets `internBytesVC V b` for every byte string
`b` and the code at `st_mk_bytelit` meets `mkByteLitVC V lr`, with any reservation `dg`. -/
theorem paByteVal_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2) (entry : PState → Nat → ExprRec → Except Exit PState)
    (hentry : ByteEntry entry) (lr : BitVec 64) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ b : ByteArray, (internBytesVC V b).Meets dg
      (Kraken.Labels.label! "st_intern_str"))
    (hmk : (mkByteLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_bytelit")) :
    (byteC V entry lr).Meets (dg + 16) (Kraken.Labels.label! "pa_byteval") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨hok, hvok, hdi, hrg, hinv⟩ := hargs
  obtain ⟨xs, hx⟩ := regs_byte hrg
  have hbuf : buf lr x.r t.noMem =
      ((t.regs.rsi.toBitVec ↦ᵣ (xs.data.toList.map UInt8.toBitVec)) ∗ LitCell t.regs.r14.toBitVec lr) := by
    rw [hx]; rfl
  simp only [byteC, hbuf] at hmem
  have hacc' : (byteC V entry lr).acc x t := by
    obtain ⟨a1, a2, a3, a4⟩ := hacc
    refine ⟨a1, a2, a3, ?_⟩
    rw [hx] at a4 ⊢
    exact a4
  exact (cuts V entry lr dg x xs R ra t).runs_label (fun | .entry => r_entry hk V entry hentry lr dg hdg hin hmk x hx R ra t) .entry
    rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hal,
      ⟨hok, hvok, hdi, by rw [hx] at hrg ⊢; exact hrg, hinv⟩, hacc', hstk⟩ hmem

end ConLecheX86.F2.Prove.F1.PaByteVal
