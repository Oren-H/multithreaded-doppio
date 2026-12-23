import ConLecheX86.F2.Prove.Head.RCtorBase
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Prove.F7.ReduceProjWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.Env (EnvRep nw)
open ConLecheX86.Prove.Env.TblWord ConLecheX86.F2.Prove.Env.TblWord

namespace ConLecheX86.F2.Prove.Head

variable [XHost]

/-- `SameT` without `rsi`. -/
structure SameU (q₀ q : MachineData) : Prop where
  rbx : q.regs.rbx = q₀.regs.rbx
  rbp : q.regs.rbp = q₀.regs.rbp
  rsp : q.regs.rsp = q₀.regs.rsp
  r12 : q.regs.r12 = q₀.regs.r12
  r13 : q.regs.r13 = q₀.regs.r13
  r14 : q.regs.r14 = q₀.regs.r14
  r15 : q.regs.r15 = q₀.regs.r15
  df : q.df = q₀.df

omit [XHost] in
theorem SameU.trans {a b c : MachineData} (h1 : SameU a b) (h2 : SameU b c) : SameU a c :=
  ⟨h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp, h2.rsp.trans h1.rsp, h2.r12.trans h1.r12, h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15,
    h2.df.trans h1.df⟩

omit [XHost] in
theorem ews_word {w : BitVec 64} : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [sw_low, BitVec.toNat_ofNat]
  have : ConLecheX86.Prove.Store.fld w 0 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
theorem ews_hword {w : BitVec 64} : BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [sw_hi, BitVec.toNat_ofNat]
  have : ConLecheX86.Prove.Store.fld w 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
theorem hi32_lt (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)

omit [XHost] in
/-- The low half of a word is its field. -/
theorem word_lo (w : BitVec 64) : BitVec.setWidth 32 (BitVec.ofNat 64 (ConLecheX86.Prove.Store.fld w 0 32)) = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
  omega

omit [XHost] in
theorem idx_o1 {o : Nat} (h : o < 2 ^ 32) : (BitVec.ofNat 64 o * 8#64 + 8#64).toNat / 8 = o + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The number of arguments in bytes. -/
theorem cnt4 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 64 a + BitVec.ofNat 64 b) <<< 2 = BitVec.ofNat 64 (4 * (a + b)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
theorem zx32 {a : Nat} (ha : a < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- Name `r10` by its value. -/
theorem wpS_r10 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (ha : s.regs.r10.toBitVec = a) (h : wpS rest Q E { s with regs := { s.regs with r10 := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with r10 := UInt64.ofBitVec a } } = s := by
    rw [← ha, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

/-- Name `r9` by its value. -/
theorem wpS_r9 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} {a : BitVec 64}
    (ha : s.regs.r9.toBitVec = a) (h : wpS rest Q E { s with regs := { s.regs with r9 := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with r9 := UInt64.ofBitVec a } } = s := by
    rw [← ha, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

set_option maxHeartbeats 1600000 in
/-- **The end of `wm_run__ctor_g`**: the two lists of levels, the constructor's type, no argument at all. -/
theorem g_tail {us : List (BitVec 32)} {ews : List (BitVec 64)} {F : SepProp} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {q : MachineData}
    (hRd : RdOK q.regs.r15.toBitVec (4 * us.length)) (hwE : WrOK q.regs.r8.toBitVec (8 * ews.length)) {o' o pl u : Nat}
    (hbx : q.regs.rbx.toBitVec.toNat + 8 ≤ us.length) (h10 : q.regs.r10.toBitVec = q.regs.r8.toBitVec + BitVec.ofNat 64 o' * 8#64) (ho' : o' < 2 ^ 32)
    (hob : o' + 6 ≤ ews.length) (h9 : q.regs.r9.toBitVec = q.regs.r8.toBitVec + BitVec.ofNat 64 (8 * o)) (hoB : o + 6 ≤ ews.length) (hcap : ews.length < 2 ^ 32)
    (hu : us.getD (q.regs.rbx.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 u) (hu32 : u < 2 ^ 32) (hul : u + 4 ≤ us.length)
    (hq : ConLecheX86.Prove.Store.fld (ews.getD (o' + 1) 0#64) 32 32 = pl) (hqlt : pl < ews.length)
    {n1 n2 : Nat} (hn1 : n1 < 2 ^ 64) (h1 : u64At us (u + 2) = BitVec.ofNat 64 n1) (h2 : ConLecheX86.Prove.Store.fld (ews.getD pl 0#64) 0 32 = n2)
    (hstop : n1 ≠ n2 → ∀ q', SameT q q' → ExitS E (Kraken.Labels.label! "wm_run__stop") q' (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec us ∗ (q.regs.r8.toBitVec ↦₆₄* ews) ∗ F)))
    (hok : n1 = n2 → q.regs.rcx.toBitVec = 0#64 → ∀ q', SameT q q' → ExitS E (Kraken.Labels.label! "wm_run__ctor_ok") q' (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec us ∗ (q.regs.r8.toBitVec ↦₆₄* ews) ∗ F)))
    (hgo : n1 = n2 → q.regs.rcx.toBitVec ≠ 0#64 → ∀ q', SameT q q' → q'.regs.rcx = q.regs.rcx →
      q'.regs.rdx.toBitVec.toNat = ConLecheX86.Prove.Store.fld (ews.getD (o + 2) 0#64) 0 32 → wpS [] Q E q' (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec us ∗ (q.regs.r8.toBitVec ↦₆₄* ews) ∗ F))) :
    wpS (⸨prog|
      movl 12(%r15,%rbx,4), %eax
      movl 12(%r10), %edi
      movl (%r8,%rdi,8), %edi
      cmpq %rdi, 8(%r15,%rax,4)
      jne wm_run__stop
      movl 16(%r9), %edx
      testq %rcx, %rcx
      je wm_run__ctor_ok⸩) Q E q (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec us ∗ (q.regs.r8.toBitVec ↦₆₄* ews) ∗ F)) := by
  have hoN : (BitVec.ofNat 64 o').toNat = o' := ofNat_toNat32 ho'
  have hq32 : pl < 2 ^ 32 := by omega
  have hqN : (BitVec.ofNat 64 pl).toNat = pl := ofNat_toNat32 hq32
  have huN : (BitVec.ofNat 64 u).toNat = u := ofNat_toNat32 hu32
  have hul' : (BitVec.ofNat 64 u).toNat + 4 ≤ us.length := by rw [huN]; exact hul
  refine wpS_r9 h9 ?_
  refine wpS_r10 h10 ?_
  xstep
  rw [hoN, ews_hword, hq, hu, zx32 hu32]
  have hn2 : n2 < 2 ^ 32 := by rw [← h2]; exact lo32_lt _
  xstep
  case ht =>
    rename_i hc
    rw [huN, h1, idx_o hq32, ews_word, h2] at hc
    refine hstop (fun e => ?_) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [e] at hc; simp at hc
  case ht =>
    rename_i hc _ hz
    rw [huN, h1, idx_o hq32, ews_word, h2] at hc
    have e : n1 = n2 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    exact hok e hz _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i hc _ hz
  rw [huN, h1, idx_o hq32, ews_word, h2] at hc
  have e : n1 = n2 := by
    have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
  refine hgo e (fun h => by rw [h] at hz; simp at hz) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ?_
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (ews.getD ((BitVec.ofNat 64 (8 * o) + 16#64).toNat / 8) 0#64))).toNat = _
  rw [sw_low, show (BitVec.ofNat 64 (8 * o) + 16#64).toNat / 8 = o + 2 by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]

/-- The environment's cells beside ENV's words. -/
def ERest (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

omit [XHost] in
theorem ecells_split (S : BitVec 64) (e : EnvImg) (F : SepProp) : EnvCells S e ∗ F = (e.eb ↦₆₄* e.ews) ∗ (ERest S e ∗ F) := by
  apply SepProp.Entails.antisymm <;> (simp only [EnvCells, ERest]; xent)

theorem wpS_memEq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P P' : SepProp} (h : P = P')
    (hw : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := h ▸ hw

set_option maxHeartbeats 8000000 in
theorem g_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {T : MachineState → Prop} {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg}
    (hok : StoreImgOK2 st img) (henv : EnvOKW fe st img e) (heA : EnvAcc e) {Sb : BitVec 64} {F : SepProp} {q : MachineData}
    (hRd : RdOK q.regs.r15.toBitVec (4 * img.us.length))
    {S i t c us n : Nat} {vS : NodeN} {cvC : CValH} {nP nF : Nat} {ind : Handle} {lst : List Handle} {o : Nat}
    (hS : st.node? S = some (.n vS)) (hi : i < 2 ^ 64) (hv : st.viewE? t = some (.const c us)) (hbx : q.regs.rbx.toBitVec.toNat = t)
    (hl : st.viewLs? us = some lst) (hc : fe.base.findH st c = some (.ctorInfo cvC nP nF ind)) (h9 : q.regs.r9.toBitVec = e.eb + BitVec.ofNat 64 (8 * o))
    (hro : CRecOK e.ews e.et o (.ctorInfo cvC nP nF ind)) (h8 : q.regs.r8.toBitVec = e.eb) (hax : q.regs.rax.toBitVec.toNat = S)
    (hsi : q.regs.rsi.toBitVec = BitVec.ofNat 64 i) (hdx : q.regs.rdx.toBitVec = BitVec.ofNat 64 c) (hcx : q.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * n))
    (hn : n ≤ 1024)
    (hstop : ctorFieldV st fe S i c lst.length cvC n = none → ∀ q', SameU q q' → ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__stop") q'
      (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (EnvCells Sb e ∗ F))))
    (hgo : ∀ j, ctorFieldV st fe S i c lst.length cvC n = some j → ∀ q', SameU q q' → q'.regs.rsi.toBitVec = BitVec.ofNat 64 j →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__ctor_ok") q'
      (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (EnvCells Sb e ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wm_run__ctor_g") q
      (SepProp.Satisfies (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (EnvCells Sb e ∗ F))) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hr := henv.rep
  obtain ⟨hwE0, -, -, -⟩ := heA
  have hSl : q.regs.rax.toBitVec.toNat + 5 < img.us.length := by rw [hax]; exact ConLecheX86.F2.Prove.Env.name_word_lt hok hS
  simp only [EnvCells] at hm0
  rw [← h8] at hm0 hwE0 h9
  xgoto hk hm0
  refine wpS_r9 h9 ?_
  xrun hk stops ["wm_run__stop", "wm_run__ctor_ok", "wm_run__ctor_ty"]
  case ht =>
    have hz : img.us.getD (q.regs.rax.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hax] at hz
    have h0 : nw img.us S = 0 := by rw [nw_eqU]; exact u32_eqU hz
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    unfold ctorFieldV; rw [base_none_of_nw hr hS h0]
  have hnz : (img.us.getD (q.regs.rax.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
  rw [hax] at hnz
  have hne : nw img.us S ≠ 0 := by rw [nw_eqU]; exact u32_neU hnz
  obtain ⟨cS, hbS, -, hcrec, htab⟩ := base_of_nw hr hS hne
  have hetl := hr.et_le
  have hcap := hr.ews_cap
  have hb : nw img.us S + 6 ≤ e.ews.length := by have := hcrec.1; omega
  have ho32 := nw_ltU img.us S
  have hoN : (BitVec.ofNat 64 (nw img.us S)).toNat = nw img.us S := ofNat_toNat32 ho32
  rw [hax, sw_nwU]
  xrun hk stops ["wm_run__stop", "wm_run__ctor_ok", "wm_run__ctor_ty"]
  case ht =>
    have hk4 : (BitVec.setWidth 8 (e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw img.us S) * 8#64) / 8) 0#64) == 4#8) = false := by assumption
    rw [idx_o ho32] at hk4
    have hkind : kindOf e.ews (nw img.us S) ≠ 4 := sw8_ne hk4
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hkind h.1))] at htab
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    unfold ctorFieldV; rw [htab]; split <;> first | rfl | (rename_i h2; cases h2)
  case ht =>
    have hc5 : BitVec.setWidth 32 (e.ews.getD ((BitVec.ofNat 64 (nw img.us S) * 8#64 + 40#64).toNat / 8) 0#64) = 0#32 := by assumption
    rw [idx_o5 ho32] at hc5
    have hc5' : c5Of e.ews (nw img.us S) = 0 := sw32_eq hc5
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2 hc5'))] at htab
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ?_ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    unfold ctorFieldV; rw [htab]; split <;> first | rfl | (rename_i h2; cases h2)
  have hk4 : BitVec.setWidth 8 (e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (nw img.us S) * 8#64) / 8) 0#64) = 4#8 := by assumption
  have hc5 : (BitVec.setWidth 32 (e.ews.getD ((BitVec.ofNat 64 (nw img.us S) * 8#64 + 40#64).toNat / 8) 0#64) == 0#32) = false := by assumption
  rw [idx_o ho32] at hk4
  rw [idx_o5 ho32] at hc5
  have hkind : kindOf e.ews (nw img.us S) = 4 := sw8_eq hk4
  have hc5' : c5Of e.ews (nw img.us S) ≠ 0 := sw32_ne hc5
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hc5'⟩)] at htab
  obtain ⟨cvS, caps, rfl⟩ := ind_of_kind hcrec hkind
  have hval : ∀ T, ctorFieldV st fe S i c lst.length cvC n = T ↔ (if lst.length = cvS.lps.length ∧ (tableAt e.ews (c5Of e.ews (nw img.us S)) (.indInfo cvS caps)).ctor = c ∧
      n = (tableAt e.ews (c5Of e.ews (nw img.us S)) (.indInfo cvS caps)).numParams + (tableAt e.ews (c5Of e.ews (nw img.us S)) (.indInfo cvS caps)).numFields ∧
      i < (tableAt e.ews (c5Of e.ews (nw img.us S)) (.indInfo cvS caps)).numFields ∧ (Red.peelPisS st n cvC.type).isSome then
        some ((tableAt e.ews (c5Of e.ews (nw img.us S)) (.indInfo cvS caps)).numParams + i) else none) = T := by
    intro T; unfold ctorFieldV; rw [hbS, htab]
  obtain ⟨kk, cc, hcc, hoff⟩ : ∃ (kk : Nat) (cc : CInfoH), fe.base.consts[kk]? = some cc ∧ e.off[kk]? = some (nw img.us S) := by
    obtain ⟨k, c', h1, h2, -⟩ := ConLecheX86.F2.Prove.Env.findTableV_of_nw hr hS rfl hne
    exact ⟨k, c', h1, h2⟩
  have hin := hr.tables_in kk cc _ hcc hoff hkind hc5'
  have hpb : c5Of e.ews (nw img.us S) + 2 ≤ e.ews.length := by unfold tableWords at hin; omega
  have hp32 : c5Of e.ews (nw img.us S) < 2 ^ 32 := lo32_lt (e.ews.getD (nw img.us S + 5) 0#64)
  have hpN : (BitVec.ofNat 64 (c5Of e.ews (nw img.us S))).toNat = c5Of e.ews (nw img.us S) := ofNat_toNat32 hp32
  rw [idx_o5 ho32, sw_c5]
  xrun hk stops ["wm_run__stop", "wm_run__ctor_ok", "wm_run__ctor_ty"]
  case ht =>
    have hct : (BitVec.setWidth 32 q.regs.rdx.toBitVec ==
      BitVec.setWidth 32 (e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (c5Of e.ews (nw img.us S)) * 8#64) / 8) 0#64)) = false := by assumption
    rw [idx_o hp32] at hct
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ((hval _).2 (ite_eq_right ?_)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rintro ⟨-, h1, -⟩
    rw [hdx, ← h1] at hct
    refine absurd hct ?_
    rw [Bool.not_eq_false, beq_iff_eq]
    exact word_lo _
  case ht =>
    have hlt : q.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (e.ews.getD (BitVec.ofNat 64 (c5Of e.ews (nw img.us S))).toNat 0#64 >>> 32))) = false := by
      assumption
    rw [hpN] at hlt
    have hi' := ult_hi_false hlt
    rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at hi'
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ((hval _).2 (ite_eq_right ?_)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rintro ⟨-, -, -, h1, -⟩
    exact hi' h1
  case ht =>
    have hcn := ‹(q.regs.rcx.toBitVec == _) = false›
    rw [idx_o1 hp32, hpN, ews_word, ews_hword, hcx, cnt4 (lo32_lt _) (hi32_lt _)] at hcn
    refine ExitS_congr rfl rfl (by simp only [EnvCells]; rw [← h8]) (hstop ((hval _).2 (ite_eq_right ?_)) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    rintro ⟨-, -, h1, -⟩
    refine absurd hcn ?_
    rw [Bool.not_eq_false, beq_iff_eq]
    congr 2
  have hct : BitVec.setWidth 32 q.regs.rdx.toBitVec =
      BitVec.setWidth 32 (e.ews.getD (BitVec.toNat (BitVec.ofNat 64 (c5Of e.ews (nw img.us S)) * 8#64) / 8) 0#64) := by assumption
  rw [idx_o hp32] at hct
  have hlt : q.regs.rsi.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (e.ews.getD (BitVec.ofNat 64 (c5Of e.ews (nw img.us S))).toNat 0#64 >>> 32))) = true := by
    assumption
  rw [hpN] at hlt
  have hi' := ult_hi hlt
  rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at hi'
  have hcn := ‹q.regs.rcx.toBitVec = _›
  rw [idx_o1 hp32, hpN, ews_word, ews_hword, hcx, cnt4 (lo32_lt _) (hi32_lt _)] at hcn
  obtain ⟨-, hF3, hbx8, ⟨wc, hwc⟩, hc32, hus32, -, ht32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hok hv
  have hbx8' : q.regs.rbx.toBitVec.toNat + 8 ≤ img.us.length := by omega
  rw [idx_o1 hp32, hpN, ews_word, ews_hword, hsi, ← BitVec.ofNat_add]
  obtain ⟨lst', hl', hlen, husl, -⟩ := ConLecheX86.F2.Prove.F7.ReduceProj.const_ls hok hv
  rw [hl] at hl'; cases hl'
  obtain ⟨hql, hq0, -⟩ := hcrec.2.2.1
  have hqlt : ConLecheX86.Prove.Store.fld (e.ews.getD (nw img.us S + 1) 0) 32 32 < e.ews.length := by unfold listWords at hql; omega
  have hro6 := hro.1
  have hoB : o + 6 ≤ e.ews.length := by omega
  have hnn : n = ConLecheX86.Prove.Store.fld (e.ews.getD (c5Of e.ews (nw img.us S) + 1) 0#64) 0 32 +
      ConLecheX86.Prove.Store.fld (e.ews.getD (c5Of e.ews (nw img.us S)) 0#64) 32 32 := by
    have h1 := lo32_lt (e.ews.getD (c5Of e.ews (nw img.us S) + 1) 0#64)
    have h2 := hi32_lt (e.ews.getD (c5Of e.ews (nw img.us S)) 0#64)
    have := congrArg BitVec.toNat hcn; simp only [BitVec.toNat_ofNat] at this; omega
  have hct' : ConLecheX86.Prove.Store.fld (e.ews.getD (c5Of e.ews (nw img.us S)) 0#64) 0 32 = c := by
    rw [hdx, ← word_lo (e.ews.getD _ _)] at hct
    have h1 := lo32_lt (e.ews.getD (c5Of e.ews (nw img.us S)) 0#64)
    have := congrArg BitVec.toNat hct; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  have hME : ∀ F, EnvCells Sb e ∗ F = (e.eb ↦₆₄* e.ews) ∗ (ERest Sb e ∗ F) := ecells_split Sb e
  refine wpS_memEq (P' := X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (q.regs.r8.toBitVec ↦₆₄* e.ews) ∗ (ERest Sb e ∗ F)) ?_ ?_
  · rw [h8, ← hME]; simp only [EnvCells]
  have hMM : (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (q.regs.r8.toBitVec ↦₆₄* e.ews) ∗ (ERest Sb e ∗ F)) =
      (X86WP.Heap.pointsToWords32 q.regs.r15.toBitVec img.us ∗ (EnvCells Sb e ∗ F)) := by rw [h8, hME]
  refine g_tail (o' := nw img.us S) (o := o) (u := us) (n1 := lst.length) (n2 := cvS.lps.length) hRd hwE0 hbx8' rfl ho32 hb rfl hoB hcap
    (by rw [hbx]; exact hF3) hus32 husl rfl hqlt (ConLecheX86.F2.Prove.F7.ReduceProj.ls_len_lt hok hl) hlen hq0 ?_ ?_ ?_
  · intro hne' q' hs'
    refine ExitS_congr rfl rfl (congrArg SepProp.Satisfies hMM) (hstop ((hval _).2 (ite_eq_right ?_)) _ ⟨hs'.rbx, hs'.rbp, hs'.rsp, hs'.r12, hs'.r13, hs'.r14, hs'.r15, hs'.df⟩)
    rintro ⟨h1, -⟩; exact hne' h1
  · intro he hz q' hs'
    have hn0 : n = 0 := by
      have hz' : q.regs.rcx.toBitVec = 0#64 := hz
      rw [hcx] at hz'; have := congrArg BitVec.toNat hz'; simp only [BitVec.toNat_ofNat] at this; omega
    omega
  · intro he hz q' hs' hcx' hdx'
    xrun hk stops ["wm_run__ctor_ty"]
    have hq15 : q'.regs.r15 = q.regs.r15 := hs'.r15
    have hn1 : n - 1 + 1 = n := by omega
    have hwN : nw img.us c ≠ 0 := fun h0 => by
      have := base_none_of_nw hr hwc h0; rw [hc] at this; cases this
    obtain ⟨c', hb', hfv', -, -⟩ := base_of_nw hr hwc hwN
    rw [hc] at hb'; cases hb'
    have hlt : LiveE st cvC.type := henv.types.live hfv'
    refine ExitS_congr rfl rfl (by rw [hq15]; exact congrArg SepProp.Satisfies hMM) (ty_runs hk hok (F := EnvCells Sb e ∗ F) (q₀ := q') (by rw [hq15]; exact hRd) (n - 1)
      cvC.type q' (SameT.refl _) ?_ ?_ (by omega) hlt ?_ ?_)
    · rw [hdx']; exact hro.2.2.2.1
    · rw [hcx']; show q.regs.rcx.toBitVec = _; rw [hcx, hn1]
    · intro hpe q'' hs''
      rw [hn1] at hpe
      rw [hq15]
      refine hstop ((hval _).2 (ite_eq_right ?_)) _ ⟨hs''.rbx.trans hs'.rbx, hs''.rbp.trans hs'.rbp, hs''.rsp.trans hs'.rsp, hs''.r12.trans hs'.r12,
        hs''.r13.trans hs'.r13, hs''.r14.trans hs'.r14, hs''.r15.trans hs'.r15, hs''.df.trans hs'.df⟩
      rintro ⟨-, -, -, -, h1⟩; rw [hpe] at h1; cases h1
    · intro hpe q'' hs''
      rw [hn1] at hpe
      rw [hq15]
      refine hgo _ ((hval _).2 (ite_eq_left ⟨he, hct', hnn, hi', hpe⟩)) _ ⟨hs''.rbx.trans hs'.rbx, hs''.rbp.trans hs'.rbp, hs''.rsp.trans hs'.rsp, hs''.r12.trans hs'.r12,
        hs''.r13.trans hs'.r13, hs''.r14.trans hs'.r14, hs''.r15.trans hs'.r15, hs''.df.trans hs'.df⟩ ?_
      rw [hs''.rsi, hs'.rsi]
      show BitVec.ofNat 64 _ + BitVec.ofNat 64 i = _
      rw [BitVec.ofNat_add]; rfl

end ConLecheX86.F2.Prove.Head
