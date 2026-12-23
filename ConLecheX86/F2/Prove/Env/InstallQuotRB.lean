import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Roots.R02Intern
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open ConLecheX86.Prove
open ConLecheX86.Prove.Env.QuotAt
open ConLecheX86.Prove.Env.InstallQuot (D spineAt sat_region_words)

variable [XHost]

/-! ## Local `rfl` forms of other modules' definitions (no foreign equation lemmas) -/

omit [XHost] in
theorem rb_lpsOff (V : Tables2) (x : Args V) :
    lpsOff V x = (x.d.dw.getD (4 * x.j + 1) 0#64).toNat / 2 ^ 32 := rfl

omit [XHost] in
theorem rb_lpsAddr (V : Tables2) (x : Args V) :
    lpsAddr V x = x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x) := rfl

omit [XHost] in
theorem rb_lpsWords (k : Nat) : F1.Decl.lpsWords k = (k + 2) / 2 := rfl

omit [XHost] in
theorem rb_u32At0 (ws : List (BitVec 64)) (o : Nat) : F1.Decl.u32At ws o 0 = (ws.getD o 0#64).toNat % 2 ^ 32 := by
  show (ws.getD (o + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 = _
  simp

omit [XHost] in
theorem rb_u32At1 (ws : List (BitVec 64)) (o : Nat) :
    F1.Decl.u32At ws o 1 = (ws.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 32 := by
  show (ws.getD (o + 1 / 2) 0#64).toNat / 2 ^ (32 * (1 % 2)) % 2 ^ 32 = _
  simp

omit [XHost] in
theorem rb_recN_lift : recN .lift = 5 := rfl
omit [XHost] in
theorem rb_recN_ind : recN .ind = 4 := rfl

omit [XHost] in
theorem rb_recN {q : QuotKind} (hq : q = .lift ∨ q = .ind) : 4 ≤ recN q ∧ recN q ≤ 5 := by
  rcases hq with rfl | rfl
  · rw [rb_recN_lift]; omega
  · rw [rb_recN_ind]; omega

/-! ## Exits, memory -/

omit [XHost] in
/-- An exit whose cut ghost is read from the memory: split the memory by the ghost first. -/
theorem rb_exit_ex {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    {α : Type} (Q : α → DataMem → Prop) (hM : ∀ m, M m → ∃ y, Q y m) (h : ∀ y, ExitS E a s (Q y)) :
    ExitS E a s M :=
  fun m hm => let ⟨y, hy⟩ := hM m hm; h y m hy

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem rb_any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
/-- The 64 bytes left of the grant after the four pushes: the call slot and the seven slots. -/
theorem rb_slots (r : BitVec 64) :
    memRegion (r - 32#64 - BitVec.ofNat 64 (D - 8 - 8 - 8 - 8)) (D - 8 - 8 - 8 - 8) =
      memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 56 := by
  have e0 : r - 32#64 - BitVec.ofNat 64 (D - 8 - 8 - 8 - 8) = r - 96#64 := by
    rw [show D - 8 - 8 - 8 - 8 = 64 from rfl]; bv_omega
  rw [e0, show D - 8 - 8 - 8 - 8 = 8 + 56 from rfl, memRegion_split _ 8 56 (by decide),
    show r - 96#64 + BitVec.ofNat 64 8 = r - 88#64 by bv_omega]

omit [XHost] in
/-- The memory at the spine loop from the frame with its seven slots as a region. -/
theorem rb_lowmem_intro {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {img : StoreImg2} {vi : V.Img} {e : EnvImg} {m : DataMem}
    (hm : m ⊨ memRegion s.regs.rsp.toBitVec 56 ∗ (((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec img vi e ∗ R))) :
    ∃ sl : List (BitVec 64), sl.length = 7 ∧ m ⊨ LowMem V x R ra t s sl img vi e := by
  have hm' : m ⊨ emp ∗ memRegion s.regs.rsp.toBitVec (8 * 7) ∗ (((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (CellsAt V x t.regs.r15.toBitVec t.regs.r14.toBitVec img vi e ∗ R)) := by
    rw [SepProp.emp_sepConj]; exact hm
  obtain ⟨sl, hl, hm2⟩ := sat_region_words (by decide) hm'
  refine ⟨sl, hl, ?_⟩
  rw [SepProp.emp_sepConj] at hm2
  delta LowMem
  xsep hm2

/-- The exit into the spine loop from the prologue: the seven slot words are read from the memory. -/
theorem rb_exit_dom {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t : MachineData}
    {post : MachineState → Prop} {n : Nat} {s : MachineData} {M : DataMem → Prop}
    (hM : ∀ m, M m → ∃ sl : List (BitVec 64), sl.length = 7 ∧ m ⊨ LowMem V x R ra t s sl x.img x.vi x.e)
    (h : ∀ sl : List (BitVec 64), ExitS (fun a s' => Runs a s' ((cuts V x R ra t).Tgt post n))
      (Kraken.Labels.label! "env_install_quot__dom") s
      (fun m => sl.length = 7 ∧ m ⊨ LowMem V x R ra t s sl x.img x.vi x.e)) :
    ExitS (fun a s' => Runs a s' ((cuts V x R ra t).Tgt post n)) (Kraken.Labels.label! "env_install_quot__dom") s M :=
  rb_exit_ex _ hM h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_rec {k : Nat} (hk : XInfixAt code k) (V : Tables2) (x : Args V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) .recA := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, ⟨-, -, hdf, hkept⟩, hal, hdi, hst, hacc, ⟨hsr, hsw⟩⟩, hq, hsi⟩ :=
    hpre
  have hacc0 := hacc
  obtain ⟨hSA, hVA, hEA, ⟨hDS, hDB, hBB⟩, hHA⟩ := hacc
  have hjlt := hst.jlt
  have hdg := hst.dgeom
  have htle := hst.top_le
  have hbcap := hst.bw_cap
  have hdiN : s.regs.rdi.toBitVec.toNat = x.d.db.toNat + 32 * x.j := by
    rw [hdi, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsw' : WrOK (s.regs.rsp.toBitVec - 96#64) 104 := hsw
  have hoff12 : (s.regs.rdi.toBitVec + 12#64 - x.d.db).toNat = 32 * x.j + 12 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hdiN]; omega
  have hoff16 : (s.regs.rdi.toBitVec + 16#64 - x.d.db).toNat = 32 * x.j + 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hdiN]; omega
  have hkr : x.r = .quotDecl x.q x.cv := by
    rcases hst.kind with h | ⟨hs, -⟩
    · exact h
    · rcases hq with h | h <;> rw [h] at hs <;> cases hs
  obtain ⟨-, ⟨-, hlps, hty⟩, -⟩ : (x.d.dw.getD (4 * x.j) 0#64).toNat = 5 + 256 * F1.Decl.quotCode x.q ∧
      F1.Decl.CVAt x.d.bw x.d.top (x.d.dw.getD (4 * x.j + 1) 0#64) (x.d.dw.getD (4 * x.j + 2) 0#64).toNat x.cv ∧
      (x.d.dw.getD (4 * x.j + 3) 0#64).toNat = 0 := by
    have h := hst.rcd; rw [hkr] at h; exact h
  obtain ⟨hlb, hl0, hli⟩ := hlps
  rw [rb_lpsWords] at hlb
  rw [← rb_lpsOff, rb_u32At0] at hl0
  have hlo : lpsOff V x + 1 ≤ x.d.bw.length := by rw [← rb_lpsOff] at hlb; omega
  have hw1 := (x.d.dw.getD (4 * x.j + 1) 0#64).isLt
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> (8 * 4)))).toNat =
      lpsOff V x := by
    rw [rb_lpsOff]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hidx' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64 >>> 32))).toNat =
      lpsOff V x := hidx
  delta Cells CellsAt StoreCells2 F1.Decl.DeclCells EnvCells at hmem ⊢
  rw [← h14, ← h15] at hmem hSA ⊢
  rw [← h14] at hVA hHA hDS
  xrun hk
  rw [hoff12, show (32 * x.j + 12) / 8 = 4 * x.j + 1 by omega, show (32 * x.j + 12) % 8 = 4 by omega]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, rb_any_of (by xent) hm⟩
  · rename_i hnz _
    rw [hidx'] at hnz
    have hne : (x.d.bw.getD (lpsOff V x) 0#64).toNat % 2 ^ 32 ≠ 0 := by
      intro h0
      have e : BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x) 0#64) = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, h0]; rfl
      rw [e] at hnz; exact absurd hnz (by decide)
    obtain ⟨_, _, _, _, _, hT⟩ := hit_parts hst.img.wf hst.hit
    have hdec : (x.st.decodeE x.cv.type).isSome := by rw [hT]; rfl
    have hty32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hst.img hdec).2.2
    have hrn := rb_recN hq
    refine rb_exit_dom (fun m hm => ?_) (fun sl => ?_)
    · apply rb_lowmem_intro
      dsimp only
      xnormt
      rw [rb_slots] at hm
      rw [hbx, hbp, h12, h13] at hm
      delta CellsAt StoreCells2 F1.Decl.DeclCells EnvCells
      rw [← h14, ← h15]
      xsep hm
    · xcut (.dom sl)
      · refine ⟨⟨by rw [hsp] <;> bv_omega, ⟨h14, h15, hdf, hkept⟩, by bv_omega,
          by rw [← hsp]; exact ⟨hsr, hsw⟩, hst, hacc0, hq, hkr, hdi,
          by simp only [BitVec.toNat_setWidth, hsi]; omega⟩, hm.1, ?_, ?_, 0, [], x.cv.type, by omega, rfl, ?_,
          rfl, rfl, hdec, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
        · rw [rb_lpsAddr]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, hidx', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [show Width.W64.bits = 64 from rfl]; omega
        · intro h; rw [h, List.length_nil] at hl0; exact hne hl0
        · rw [hoff16, show (32 * x.j + 16) / 8 = 4 * x.j + 2 by omega, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            hty]
          omega
      · exact hm.2
      · bv_omega

/-! ## The spine loop and the six makers -/

omit [XHost] in
/-- At a give-up after a call: the caller's frame `R` kept out of the callee's frame `F`. -/
theorem rb_any_frame {F R G : SepProp} {m : DataMem} (h : F ⊢ R ∗ G) (hm : m ⊨ anyHeap ∗ F) :
    m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono (SepProp.sepConj_mono_right h) hm
  rw [SepProp.sepConj_comm R G, ← SepProp.sepConj_assoc] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

omit [XHost] in
/-- Tag 7 is the forallE node. -/
theorem rb_tag7 {v : Node} (h : tagOf v = 7) : ∃ a b, v = .e (.forallE a b) := by
  cases v <;> (try (rename_i w; cases w)) <;> first | exact ⟨_, _, rfl⟩ | (simp [tagOf] at h)

omit [XHost] in
/-- The children of a decodable forallE node decode. -/
theorem rb_dec_pi {st : Store} {h a b : Handle} (hv : st.viewE? h = some (.forallE a b))
    (hd : (st.decodeE h).isSome) : (st.decodeE a).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  split at hd
  · split at hd
    · rw [ConLecheX86.Link.opt2_isSome, Bool.and_eq_true] at hd; exact hd
    · cases hd
  · cases hd

omit [XHost] in
/-- One more step down the spine: the domain appended, the body next. -/
theorem rb_spine_succ {st : Store} {a b h : Handle} (hv : st.viewE? h = some (.forallE a b)) :
    ∀ (i : Nat) (h0 : Handle) (ds : List Handle), spineDoms st i h0 = some ds → spineAt st i h0 = some h →
      spineDoms st (i + 1) h0 = some (ds ++ [a]) ∧ spineAt st (i + 1) h0 = some b
  | 0, h0, ds, hd, ha => by
    simp only [spineDoms, Option.some.injEq] at hd
    simp only [spineAt, Option.some.injEq] at ha
    subst hd; subst ha
    simp only [spineDoms, spineAt, hv, Option.map_some, List.nil_append, and_self]
  | i + 1, h0, ds, hd, ha => by
    rw [spineDoms] at hd
    rw [spineAt] at ha
    split at hd
    · rename_i d b' hv0
      rw [hv0] at ha
      simp only at ha
      obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨h1, h2⟩ := rb_spine_succ hv i b' ds' hds' ha
      refine ⟨?_, ?_⟩
      · rw [spineDoms, hv0]; simp only; rw [h1]; rfl
      · rw [spineAt, hv0]; exact h2
    · cases hd

omit [XHost] in
theorem rb_spineDoms_len {st : Store} : ∀ (i : Nat) (h0 : Handle) (ds : List Handle),
    spineDoms st i h0 = some ds → ds.length = i
  | 0, h0, ds, hd => by
    simp only [spineDoms, Option.some.injEq] at hd
    subst hd; rfl
  | i + 1, h0, ds, hd => by
    rw [spineDoms] at hd
    split at hd
    · obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp hd
      rw [List.length_cons, rb_spineDoms_len i _ ds' hds']
    · cases hd

omit [XHost] in
theorem rb_grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨l1, o1, t1, ⟨a1, a2, a3, a4, a5, a6⟩⟩ := h1
  obtain ⟨l2, o2, t2, ⟨b1, b2, b3, b4, b5, b6⟩⟩ := h2
  exact ⟨l2.trans l1, fun j hj => (o2 j (Nat.lt_of_lt_of_le hj t1)).trans (o1 j hj), Nat.le_trans t1 t2,
    b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

omit [XHost] in
/-- The first level name of a decodable list decodes. -/
theorem rb_decN_head {st : Store} {l : List Handle} {ps : List Name} {p0 : Handle}
    (hps : st.decNs l = some ps) (hp0 : l.head? = some p0) : (st.decodeN p0).isSome := by
  cases l with
  | nil => cases hp0
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hp0
    subst hp0
    cases h : st.decodeN a with
    | none => simp [Store.decNs, List.mapM_cons, h] at hps
    | some n => rfl

omit [XHost] in
open SepProp in
/-- The memory after a call whose post opens three ghost values under a pure fact. -/
theorem rb_sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem rb_wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := rb_sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
open SepProp in
theorem rb_sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

theorem rb_wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := rb_sat_open2 hm; h a b hφ m hm'

omit [XHost] in
theorem rb_pi_at {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {ent : Entry} {v : NodeE}
    (hv : st.node? h = some (.e v)) (hent : st.nodes[h]? = some ent) (hentv : ent.node = .e v)
    (htag : BitVec.setWidth 8 (img.us.getD h 0#32) = 7#8) :
    ∃ a b, st.viewE? h = some (.forallE a b) ∧ img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 a ∧
      img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := by
  obtain ⟨hhdr, hfld⟩ := hok.arena.node h ent hent
  have ht := hhdr.tag
  have h7 : fld (hdrAt img.us h) 0 8 = 7 := by
    have e := congrArg BitVec.toNat htag
    rw [BitVec.toNat_setWidth] at e
    show (BitVec.setWidth 64 (img.us.getD h 0#32)).toNat / 2 ^ 0 % 2 ^ 8 = 7
    rw [Nat.pow_zero, Nat.div_one, BitVec.toNat_setWidth]
    have hl := (img.us.getD h 0#32).isLt
    have e7 : (7#8 : BitVec 8).toNat = 7 := rfl
    omega
  rw [h7] at ht
  obtain ⟨a, b, hab⟩ := rb_tag7 ht.symm
  rw [hab] at hfld hentv
  cases hentv
  exact ⟨a, b, ConLecheX86.Link.viewE_of_node hv, hfld.1, hfld.2⟩

omit [XHost] in
theorem rb_u32_lo {a : Nat} (ha : a < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem rb_ix4 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

omit [XHost] in
theorem rb_getD_set_ne {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (hij : i ≠ j) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

omit [XHost] in
theorem rb_getD_app_left {l l' : List Handle} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [XHost] in
theorem rb_getD_app_last {l : List Handle} {a : Handle} : (l ++ [a]).getD l.length 0 = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

omit [XHost] in
theorem rb_getD_set_self {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} (hi : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]

/-- A maker's give-up, from the facts of its `ends` (each normalised first). -/
theorem rb_mk_end' {V : Tables2} {x : Args V} {R F G : SepProp} {ra : Int64} {t : MachineData} (s' : MachineData)
    {a : Int64} {n : Nat} (ha : a = Kraken.Labels.label! "cl_exhausted") (e14 : s'.regs.r14 = t.regs.r14)
    (e15 : s'.regs.r15 = t.regs.r15) (edf : s'.df = false) (ek : Kept t s')
    (hF : F ⊢ R ∗ G) (hm : s'.dmem ⊨ anyHeap ∗ F) :
    Runs a s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) n) :=
  Runs.done (Or.inl (Or.inr ⟨⟨by rw [ha]; exact GiveUp.exhausted, e14, e15, edf, ek⟩, rb_any_frame hF hm⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_dom {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hlp : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hbv : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hlam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam"))
    (hkeep : TablesKeep2 V) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) :
    (cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) (.dom sl) := by
  xenter hk
  obtain ⟨hlow, hsl, hbx, hlne, i, ds, h, hi, hcx, hax, hsd, hsa, hdecH, hslv⟩ := hpre
  have hlow0 := hlow
  obtain ⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, ⟨hsr, hsw⟩, hst, hacc, hq, hkr, h12, h13⟩ := hlow0
  have hacc0 := hacc
  obtain ⟨hSA, hVA, hEA, ⟨hDS, hDB, hBB⟩, hHA⟩ := hacc
  have hrn := rb_recN hq
  have estk : t.regs.rsp.toBitVec - BitVec.ofNat 64 D = s.regs.rsp.toBitVec - 8#64 := by
    rw [hsp, show D = 96 from rfl]; bv_omega
  rw [estk] at hsr hsw
  have hsw' : WrOK (s.regs.rsp.toBitVec - 8#64) 104 := hsw
  have hok := hst.img
  have hdsl := rb_spineDoms_len i _ ds hsd
  obtain ⟨v, hv⟩ := live_of_decodeE hdecH
  obtain ⟨ent, hent, hentv⟩ := node?_eq_some hv
  have hcl := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hh3 : h + 3 ≤ x.img.us.length := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdecH).2.1
  have r0 : X86WP.MemRd (SepProp.Satisfies (LowMem V x R ra t s sl x.img x.vi x.e))
      (t.regs.r15.toBitVec + s.regs.rax.toBitVec * 4#64) .W8 (BitVec.setWidth 8 (x.img.us.getD h 0#32)) := by
    rw [rb_ix4 _ _ h hax]
    exact MemRd.of_words32_unit_lowU (by delta LowMem CellsAt StoreCells2; xent) (by decide) (by omega)
  delta LowMem CellsAt StoreCells2 F1.Decl.DeclCells EnvCells at hmem r0 ⊢
  rw [← h14, ← h15] at hmem hSA r0 ⊢
  rw [← h14] at hVA hHA hDS
  have hSA0 := hSA
  obtain ⟨hS4, hWB, hT1, hT2, hT3⟩ := hSA
  have hjlt := hst.jlt
  have hbcap := hst.bw_cap
  obtain ⟨-, ⟨-, hlps, -⟩, -⟩ : (x.d.dw.getD (4 * x.j) 0#64).toNat = 5 + 256 * F1.Decl.quotCode x.q ∧
      F1.Decl.CVAt x.d.bw x.d.top (x.d.dw.getD (4 * x.j + 1) 0#64) (x.d.dw.getD (4 * x.j + 2) 0#64).toNat x.cv ∧
      (x.d.dw.getD (4 * x.j + 3) 0#64).toNat = 0 := by
    have h := hst.rcd; rw [hkr] at h; exact h
  obtain ⟨hlb, -, hli⟩ := hlps
  rw [rb_lpsWords, ← rb_lpsOff] at hlb
  rw [← rb_lpsOff] at hli
  have htop := hst.top_le
  have hlo : lpsOff V x + 1 ≤ x.d.bw.length := by omega
  have hoff4 : (s.regs.rbx.toBitVec + 4#64 - x.d.bb).toNat = 8 * lpsOff V x + 4 := by
    rw [hbx, rb_lpsAddr]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrbxN : s.regs.rbx.toBitVec.toNat = (x.d.bb.toNat + 8 * lpsOff V x) % 2 ^ 64 := by
    rw [hbx, rb_lpsAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨p0, hp0⟩ : ∃ p0, x.cv.lps.head? = some p0 := by
    cases hl : x.cv.lps with
    | nil => exact absurd hl hlne
    | cons a _ => exact ⟨a, rfl⟩
  have hl0 : 0 < x.cv.lps.length := by
    cases hl : x.cv.lps with
    | nil => exact absurd hl hlne
    | cons a _ => simp
  have hp0u : F1.Decl.u32At x.d.bw (lpsOff V x) 1 = p0 := by
    rw [hli 0 hl0]
    have e : x.cv.lps[0]? = some p0 := by
      rw [← hp0]; generalize x.cv.lps = l; cases l <;> rfl
    rw [List.getElem?_eq_getElem hl0] at e
    exact Option.some.inj e
  obtain ⟨_, _, _, hps, _, _⟩ := hit_parts hok.wf hst.hit
  have hp0d := rb_decN_head hps hp0
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, rb_any_of (by xent) hm⟩
  ·
    rename_i htag hnx
    obtain ⟨a, b, hvab, hfa, hfb⟩ := rb_pi_at hok hv hent hentv htag
    obtain ⟨hda, hdb⟩ := rb_dec_pi hvab hdecH
    have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hda).2.2
    have hb32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdb).2.2
    obtain ⟨hsd', hsa'⟩ := rb_spine_succ hvab i _ ds hsd hsa
    have hne : s.regs.rcx.toBitVec + 1#64 ≠ s.regs.r13.toBitVec := by
      intro e; rw [e] at hnx; simp at hnx
    have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
    have hne' : i + 1 ≠ recN x.q := by
      intro e; apply hne; apply BitVec.eq_of_toNat_eq; rw [hcx1, h13]; exact e
    xcut (.dom (sl.set i (BitVec.ofNat 64 a)))
    · refine ⟨hlow, hsl, hbx, hlne, i + 1, ds ++ [a], b, by omega, hcx1, ?_, hsd',
        hsa', hdb, ?_⟩
      · rw [hax, hfb]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmi
        · rw [rb_getD_set_ne (by omega), hslv m hlt, rb_getD_app_left (by omega)]
        · rw [hmi, rb_getD_set_self (by omega), ← hdsl, rb_getD_app_last]
    · delta LowMem CellsAt StoreCells2 F1.Decl.DeclCells EnvCells
      dsimp only
      rw [← h14, ← h15]
      rw [hax, hcx, hfa, rb_u32_lo ha32] at hm
      xsep hm
    · show 2 ^ 100 + (s.regs.r13.toBitVec.toNat - (s.regs.rcx.toBitVec + 1#64).toNat) <
        2 ^ 100 + (s.regs.r13.toBitVec.toNat - s.regs.rcx.toBitVec.toNat)
      rw [hcx1, hcx, h13]; omega
  ·
    rename_i htag hlast
    obtain ⟨a, b, hvab, hfa, hfb⟩ := rb_pi_at hok hv hent hentv htag
    obtain ⟨hda, hdb⟩ := rb_dec_pi hvab hdecH
    have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hda).2.2
    have hb32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hok hdb).2.2
    obtain ⟨hsd', -⟩ := rb_spine_succ hvab i _ ds hsd hsa
    have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hcx]; simp only [BitVec.toNat_ofNat]; omega
    have hin : i + 1 = recN x.q := by rw [← hcx1, hlast, h13]
    rw [hin] at hsd'
    have hdsl' : (ds ++ [a]).length = recN x.q := by rw [List.length_append, hdsl]; simp [hin]
    xrun hk
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.d.bw.getD ((s.regs.rbx.toBitVec + 4#64 - x.d.bb).toNat / 8) 0#64 >>>
          (8 * ((s.regs.rbx.toBitVec + 4#64 - x.d.bb).toNat % 8))))).toNat = p0 := by
      rw [hoff4, show (8 * lpsOff V x + 4) / 8 = lpsOff V x by omega,
        show (8 * lpsOff V x + 4) % 8 = 4 by omega, ← hp0u, rb_u32At1]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rw [hax, hcx, hfa, rb_u32_lo ha32]
    have hsl1 : (sl.set i (BitVec.ofNat 64 a)).length = 7 := by rw [List.length_set]; exact hsl
    xcallHe hlp with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F1)
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2, StoreCells2]
      xnormt
      xent
    case hal => xnormt; exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2]
      xnormt
      refine ⟨hok, hst.vok, ?_⟩
      rw [hrdi]; exact hp0d
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2]
      xnormt
      exact ⟨hSA0, hVA, trivial⟩
    case hstk =>
      xnormt
      exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
    case hend =>
      intro ra' a' s' hends hm'
      simp only [ConLecheX86.F2.Prove.Store.mkLParamVC, mkVC2, Kept] at hends
      xnorm_at hends
      obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
      exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
    case hret =>
      intro s1 _
      refine rb_wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -⟩ := hφ
      xnorm_at hmk1
      xnorm_at hva1
      rw [hrdi] at hmk1
      have hSA1 := StoreAcc2.of_grow hSA0 hgr1
      xrun hk
      have hrdi2 : (s.regs.r13.toBitVec - 1#64).toNat = recN x.q - 1 := by
        rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; omega
      xcallHe hbv with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        xent
      case hal => xnormt; exact hal
      case hdf => xnormt <;> rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hok1, hvok1, trivial⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hSA1, hva1, trivial⟩
      case hstk =>
        xnormt
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, Kept] at hends
        xnorm_at hends
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
      intro s2 _
      refine rb_wpS_open3 (fun st2 img2 vi2 hφ => ?_)
      obtain ⟨hmk2, hok2, hvok2, hva2, hgr2, -⟩ := hφ
      xnorm_at hmk2
      xnorm_at hva2
      rw [hrdi2] at hmk2
      have hSA2 := StoreAcc2.of_grow hSA1 hgr2
      xrun hk
      have hrdi3 : (s.regs.r13.toBitVec - 3#64).toNat = recN x.q - 3 := by
        rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; omega
      xcallHe hbv with (⟨st2, img2, vi2⟩ : MkArgs2 V) (frame := F3)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        xent
      case hal => xnormt; exact hal
      case hdf => xnormt <;> rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hok2, hvok2, trivial⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hSA2, hva2, trivial⟩
      case hstk =>
        xnormt
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, Kept] at hends
        xnorm_at hends
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
      intro s3 _
      refine rb_wpS_open3 (fun st3 img3 vi3 hφ => ?_)
      obtain ⟨hmk3, hok3, hvok3, hva3, hgr3, -⟩ := hφ
      xnorm_at hmk3
      xnorm_at hva3
      rw [hrdi3] at hmk3
      have hSA3 := StoreAcc2.of_grow hSA2 hgr3
      xrun hk
      have hrdi4 : (0#64 : BitVec 64).toNat = 0 := by
        rfl
      xcallHe hbv with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := F4)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        xent
      case hal => xnormt; exact hal
      case hdf => xnormt <;> rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hok3, hvok3, trivial⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2]
        xnormt
        exact ⟨hSA3, hva3, trivial⟩
      case hstk =>
        xnormt
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        simp only [ConLecheX86.F2.Prove.Store.mkBVarVC, mkVC2, Kept] at hends
        xnorm_at hends
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
      intro s4 _
      refine rb_wpS_open3 (fun st4 img4 vi4 hφ => ?_)
      obtain ⟨hmk4, hok4, hvok4, hva4, hgr4, -⟩ := hφ
      xnorm_at hmk4
      xnorm_at hva4
      have hSA4 := StoreAcc2.of_grow hSA3 hgr4
      obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hp0d
      obtain ⟨hwf1, hX01, -⟩ := ConLecheX86.Link.mkLParam2_spec hok.wf hn0 hmk1
      obtain ⟨hwf2, hX12, hd2⟩ := ConLecheX86.Link.mkBVar2_spec hok1.wf hmk2
      obtain ⟨hwf3, hX23, hd3⟩ := ConLecheX86.Link.mkBVar2_spec hok2.wf hmk3
      obtain ⟨hwf4, hX34, hd4⟩ := ConLecheX86.Link.mkBVar2_spec hok3.wf hmk4
      have hd3' := ConLecheX86.Link.decodeE_ext hX34 hd3
      xrun hk
      xcallHe happ with (⟨st4, img4, s3.regs.rax.toBitVec.toNat, s4.regs.rax.toBitVec.toNat⟩ :
          ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F5)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
        xnormt
        xent
      case hal => xnormt; exact hal
      case hdf => xnormt <;> rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
        xnormt
        exact ⟨hok4, by rw [hd3']; rfl, by rw [hd4]; rfl, rfl, rfl⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2]
        xnormt
        exact hSA4
      case hstk =>
        xnormt
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, Kept] at hends
        xnorm_at hends
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
      intro s5 _
      refine rb_wpS_open2 (fun st5 img5 hφ => ?_)
      obtain ⟨hmk5, hok5, hgr5⟩ := hφ
      xnorm_at hmk5
      have hvok5 := hkeep.app hmk5 hok4 hok5 hgr5 hvok4
      have hSA5 := StoreAcc2.of_grow hSA4 hgr5
      obtain ⟨hwf5, hX45, hd5⟩ := ConLecheX86.Link.mkApp2_spec hwf4 hd3' hd4 hmk5
      have hd2' := ConLecheX86.Link.decodeE_ext (hX23.trans (hX34.trans hX45)) hd2
      xrun hk
      xcallHe hlam with (⟨st5, img5, s2.regs.rax.toBitVec.toNat, s5.regs.rax.toBitVec.toNat⟩ :
          ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F6)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
        xnormt
        xent
      case hal => xnormt; exact hal
      case hdf => xnormt <;> rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
        xnormt
        exact ⟨hok5, by rw [hd2']; rfl, by rw [hd5]; rfl, rfl, rfl⟩
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC]
        xnormt
        exact hSA5
      case hstk =>
        xnormt
        exact ⟨hsr.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          hsw.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)⟩
      case hend =>
        intro ra' a' s' hends hm'
        simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, Kept] at hends
        xnorm_at hends
        obtain ⟨ha, -, e14, e15, edf, ek⟩ := hends
        exact rb_mk_end' s' ha (e14.trans h14) (e15.trans h15) edf (kept_trans hkept ek) (by xent) hm'
      intro s6 _
      refine rb_wpS_open2 (fun st6 img6 hφ => ?_)
      obtain ⟨hmk6, hok6, hgr6⟩ := hφ
      xnorm_at hmk6
      have hvok6 := hkeep.lam hmk6 hok5 hok6 hgr6 hvok5
      have hQH : quotHeadM x.st p0 (recN x.q) =
          some (s1.regs.rax.toBitVec.toNat, s6.regs.rax.toBitVec.toNat, st6) := by
        have h5' : st4.mkApp2 s3.regs.rax.toNat s4.regs.rax.toNat = some (s5.regs.rax.toNat, st5) := by
          simpa using hmk5
        have h6' : st5.mkLam2 s2.regs.rax.toNat s5.regs.rax.toNat = some (s6.regs.rax.toNat, st6) := by
          simpa using hmk6
        simp [quotHeadM, hmk1, hmk2, hmk3, hmk4, h5', h6']
      have hgrow : Grow2 x.img img6 :=
        rb_grow_trans hgr1 (rb_grow_trans hgr2 (rb_grow_trans hgr3 (rb_grow_trans hgr4 (rb_grow_trans hgr5 hgr6))))
      have hX56 := intern_ext (v := .e (.lam _ _)) hwf5 hmk6
      have hext : x.st.Ext st6 := hX01.trans (hX12.trans (hX23.trans (hX34.trans (hX45.trans hX56))))
      have hdecl : st6.decl = x.st.decl := by
        rw [intern_decl (v := .e (.lam _ _)) hmk6, intern_decl (v := .e (.app _ _)) hmk5,
          intern_decl (v := .e (.bvar _)) hmk4, intern_decl (v := .e (.bvar _)) hmk3,
          intern_decl (v := .e (.bvar _)) hmk2, intern_decl (v := .l (.param _)) hmk1]
      have henv : EnvRep st6 (EnvV.ofT x.E x.wk) img6 x.e := by
        have e1 := envRep_intern (v := .l (.param _)) hok hst.env hmk1 (fun _ h => by cases h) hgr1
        have e2 := envRep_intern (v := .e (.bvar _)) hok1 e1 hmk2 (fun _ h => by cases h) hgr2
        have e3 := envRep_intern (v := .e (.bvar _)) hok2 e2 hmk3 (fun _ h => by cases h) hgr3
        have e4 := envRep_intern (v := .e (.bvar _)) hok3 e3 hmk4 (fun _ h => by cases h) hgr4
        have e5 := envRep_intern (v := .e (.app _ _)) hok4 e4 hmk5 (fun _ h => by cases h) hgr5
        exact envRep_intern (v := .e (.lam _ _)) hok5 e5 hmk6 (fun _ h => by cases h) hgr6
      xrun hk
      xcut (.lam ((sl.set i (BitVec.ofNat 64 a)).set 5 s1.regs.rax.toBitVec) s1.regs.rax.toBitVec.toNat
        s6.regs.rax.toBitVec.toNat st6 st6 img6 vi4)
      · refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, hlow.2.2.2.1, hst, hacc0, hq, hkr, ?_, ?_⟩, ?_, ds ++ [a], p0, recN x.q,
          hsd', hp0, hQH, ?_, ?_, by omega, Nat.le_refl _, ?_, ?_, hok6, hvok6, by rw [← h14]; exact hva4, hgrow, hext,
          hdecl, henv⟩
        · xnormt; exact hsp
        · xnormt; exact h14
        · xnormt; exact h15
        · xnormt <;> rfl
        · simp only [Kept]; xnormt; exact hkept
        · xnormt; exact hal
        · xnormt; exact h12
        · xnormt; exact h13
        · exact hsl
        · rw [rb_getD_set_self (by rw [List.length_set]; omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · intro m hm
          rw [rb_getD_set_ne (by omega)]
          rcases Nat.lt_or_ge m i with hlt | hge
          · rw [rb_getD_set_ne (by omega), hslv m hlt, rb_getD_app_left (by omega)]
          · have hmi : m = i := by omega
            rw [hmi, rb_getD_set_self (by omega), ← hdsl, rb_getD_app_last]
        · xnormt; exact h13
        · xnormt
          rw [List.drop_eq_nil_of_le (by omega)]
          rfl
      · delta LowMem CellsAt F1.Decl.DeclCells EnvCells
        xnormt
        rw [← h14, ← h15]
        xsep hm
      · xnormt
        rw [h13]
        omega

end ConLecheX86.F2.Prove.Env.InstallQuot
