import ConLecheX86.F2.Prove.F11.DreadMinorBase
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code)

variable (T : TierI) [XHost]

/-! ## Helpers -/

theorem KCells_at (V : ConLecheX86.F2.Prove.F7.KView) {S B B' : BitVec 64} (x : ConLecheX86.F2.Prove.F7.KImg V)
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (B' ↦₃₂* x.img.us) ∗ KRest V S B x := by
  rw [KCells_eq, h]

theorem kids_app {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f x : Nat}
    (hv : st.viewE? h = some (.app f x)) :
    img.us.getD (h + 1) 0 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 x :=
  (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1

theorem kids_pi {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h t b : Nat}
    (hv : st.viewE? h = some (.forallE t b)) :
    img.us.getD (h + 1) 0 = BitVec.ofNat 32 t ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 b :=
  (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1

theorem flds_fvar {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h i ty : Nat}
    (hv : st.viewE? h = some (.fvar i ty)) (hi : i < 2 ^ 32) (hty : ty < 2 ^ 32) :
    img.us.getD (h + 2) 0 = BitVec.ofNat 32 i ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 ty :=
  ConLecheX86.Prove.Store.u64At_pack (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1 hi hty

theorem flds_const {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Nat}
    (hv : st.viewE? h = some (.const n us)) (hn : n < 2 ^ 32) (hus : us < 2 ^ 32) :
    img.us.getD (h + 2) 0 = BitVec.ofNat 32 n ∧ img.us.getD (h + 3) 0 = BitVec.ofNat 32 us :=
  ConLecheX86.Prove.Store.u64At_pack (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1 hn hus

/-- `classReadMinor` at the tier's context when the opener answers `some`. -/
theorem crm_some {a : IArgs T MinorArgs} {σ1 : RState} {fvs : List Handle} {concl : Handle}
    (hwf : a.σ.store.WF) (hl : LiveE a.σ.store a.a.dom) (h32 : a.a.dom < 2 ^ 32)
    (hop : @openPisAtFvarsFF2 RState T.I (piTysP a.σ.store a.a.dom).length a.a.dom a.a.d a.σ =
      .ok (some (fvs, concl), σ1))
    (hwf1 : σ1.store.WF) (hl1 : LiveE σ1.store concl) (hc32 : concl < 2 ^ 32)
    (hfv : ∀ f ∈ fvs, FVarNode σ1.store f) (hf32 : ∀ f ∈ fvs, f < 2 ^ 32)
    (hlow : ∀ sl, minorTailP σ1.store a.a.nP (posOf a.a.ms) a.a.d fvs concl = some sl →
      ∀ f ∈ fvs, IhLow σ1.store a.a.nP (posOf a.a.ms) f) :
    @classReadMinorF2 RState T.I a.a.nP (posOf a.a.ms) a.a.d a.a.dom a.σ =
      .ok (minorTailP σ1.store a.a.nP (posOf a.a.ms) a.a.d fvs concl, σ1) := by
  have := @classReadMinor_some RState T.I a.σ σ1 (by rw [T.store_eq]; exact hwf) a.a.nP (posOf a.a.ms) a.a.d
    a.a.dom (by rw [T.store_eq]; exact hl) h32 fvs concl (by rw [T.store_eq]; exact hop)
    (by rw [T.store_eq]; exact hwf1) (by rw [T.store_eq]; exact hl1) hc32 (by rw [T.store_eq]; exact hfv) hf32
  rw [T.store_eq] at this
  exact this hlow

/-- `classReadMinor` at the tier's context when the opener answers `none`. -/
theorem crm_none {a : IArgs T MinorArgs} {σ1 : RState}
    (hwf : a.σ.store.WF) (hl : LiveE a.σ.store a.a.dom) (h32 : a.a.dom < 2 ^ 32)
    (hop : @openPisAtFvarsFF2 RState T.I (piTysP a.σ.store a.a.dom).length a.a.dom a.a.d a.σ = .ok (none, σ1)) :
    @classReadMinorF2 RState T.I a.a.nP (posOf a.a.ms) a.a.d a.a.dom a.σ = .ok (none, σ1) :=
  @classReadMinor_none RState T.I a.σ σ1 (by rw [T.store_eq]; exact hwf) a.a.nP (posOf a.a.ms) a.a.d
    a.a.dom (by rw [T.store_eq]; exact hl) h32 (by rw [T.store_eq]; exact hop)

/-- A callee's give-up is `ib_class_read_minor`'s. -/
theorem out_end_of {nd : Nat} {a : IArgs T MinorArgs} {F : SepProp} {ra : Int64} {t t' st : MachineData}
    {pc : Int64} (h : ConLecheX86.Prove.Exit.GiveUpAt t' pc st) (h14 : t'.regs.r14 = t.regs.r14)
    (h15 : t'.regs.r15 = t.regs.r15) (hk : Kept t t') (hm : st.dmem ⊨ anyHeap ∗ F) :
    (minorC T nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
  ConLecheX86.F2.Prove.F11.ibC.out_end_of T (sig := minorSig nd) (m := fun x _ => @classReadMinorF2 RState T.I x.nP (posOf x.ms) x.d x.dom)
    h h14 h15 hk hm

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The frame's bytes are accessible (the stack area above `lo + 88`). -/
theorem frame_acc {t s : MachineData} {lo : BitVec 64} (h : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64)
    (ha : StackArea lo t.regs.rsp.toBitVec) (hlo : lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat) :
    RdOK s.regs.rsp.toBitVec 96 ∧ WrOK s.regs.rsp.toBitVec 96 := by
  obtain ⟨hr, hw⟩ := ha.guard (slack := 88) hlo
  have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 88 = s.regs.rsp.toBitVec := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e] at hr hw
  exact ⟨hr, hw⟩

theorem tag7 {e : NodeE} (h : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 7#32) :
    ∃ ty b, e = .forallE ty b := by
  cases e <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;>
    first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag5 {e : NodeE} (h : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 5#32) :
    ∃ f x, e = .app f x := by
  cases e <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;>
    first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag2 {e : NodeE} (h : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 2#32) :
    ∃ i ty, e = .fvar i ty := by
  cases e <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;>
    first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag4 {e : NodeE} (h : BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) = 4#32) :
    ∃ n us, e = .const n us := by
  cases e <;> simp only [ConLecheX86.Prove.Store.tagOf] at h <;>
    first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem tag_ne {e : NodeE} {n : Nat}
    (h : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)) == BitVec.ofNat 32 n) = false) :
    ConLecheX86.Prove.Store.tagOf (.e e) ≠ n := by
  intro he; rw [he] at h; simp at h

theorem not_pi {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e)
    (hn : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 7) : ∀ t b, st.viewE? h ≠ some (.forallE t b) := by
  intro t b hc; rw [hv] at hc; cases hc; exact hn rfl

theorem not_app {st : Store} {h : Nat} {e : NodeE} (hv : st.viewE? h = some e)
    (hn : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 5) : ∀ f x, st.viewE? h ≠ some (.app f x) := by
  intro f x hc; rw [hv] at hc; cases hc; exact hn rfl

theorem sN {t s : MachineData} {lo : BitVec 64} {n : Nat}
    (h : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64) (hn : lo.toNat + n ≤ t.regs.rsp.toBitVec.toNat)
    (h88 : 88 ≤ n) : s.regs.rsp.toBitVec.toNat + 88 = t.regs.rsp.toBitVec.toNat := by
  rw [h] at hn ⊢
  have := s.regs.rsp.toBitVec.isLt
  rw [BitVec.toNat_add] at hn ⊢
  simp only [BitVec.toNat_ofNat] at hn ⊢
  lia

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, edi, esi, edx, ecx, e8, e9, hA, hC⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, h9, hlive, hnP, hd, hms⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ :=
    id hA
  obtain ⟨hka, hra, ⟨hmpr, hout⟩, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88)
    (show a.lo.toNat + 88 ≤ t.regs.rsp.toBitVec.toNat by lia)
  have hsw' : WrOK (s.regs.rsp.toBitVec - 88#64) 96 := by rw [← hr]; exact hsw
  have hsr' : RdOK (s.regs.rsp.toBitVec - 88#64) 96 := by rw [← hr]; exact hsr
  clear hsw hsr
  have hS : s.regs.r14.toBitVec = a.S := by rw [hsaved.2.2.2.2.1]; exact h14
  have hB : s.regs.r15.toBitVec = a.B := by rw [hsaved.2.2.2.2.2]; exact h15
  have hIb : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hS ▸ hra.2.1
  have hlo88 : a.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by rw [← hr]; lia
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 88#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 72#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion a.lo ((s.regs.rsp.toBitVec - 88#64).toNat - a.lo.toNat) ∗
      (s.regs.r15.toBitVec ↦₃₂* a.x.img.us) ∗ KRest T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      ((s.regs.r14.toBitVec + 936#64) ↦₆₄ a.rb) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ a.rt) ∗
      ((s.regs.r14.toBitVec + 952#64) ↦₆₄ a.rl) ∗ memRegion a.rt (a.rl.toNat - a.rt.toNat) ∗
      (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗ memRegion a.a.out 24 ∗ R) ?_ ?_
  · delta minorC ibWC ibC minorSig MachineData.noMem
    dsimp only
    rw [KCells_eq, hr, frameDown11 hlo88, hS, hB]
    simp only [IbRoom]
    xent
  xrun hk
  have hlt := live_facts hrep.1 hlive
  xcut (.cnt a.a.dom 0)
  · refine ⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by rw [hr]; exact hal, hA, hC⟩, ?_, trivial, e8,
      hlive, by lia, by simp⟩
    · show t.regs.rsp.toBitVec = (s.regs.rsp.toBitVec - 88#64) + 88#64
      rw [hr]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [e8]
      have h8' : t.regs.r8.toBitVec.toNat = a.a.dom := h8
      simp only [BitVec.toNat_setWidth]
      lia
  · delta MemA Frm
    xnormt
    obtain ⟨hbx, hbp, h12, h13, -, -⟩ := hsaved
    rw [hbx, hbp, h12, h13, edi, esi, edx, ecx, e9, hS] at hm
    simp only [IbRoom]
    xsep hm
  · show Rk T (.cnt a.a.dom 0) < Rk T .entry
    simp only [Rk]
    have := (live_facts hrep.1 hlive).2.2.2.2
    lia

theorem r_cnt {k : Nat} (hk : XInfixAt code k) {no nd : Nat} (hnd : no + 96 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (a : IArgs T MinorArgs) (R : SepProp) (ra : Int64) (t : MachineData) (h kc : Nat) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.cnt h kc) := by
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hax, hbx, e8, hlh, hkh, hlen⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, h9, hlive, hnP, hd, hms⟩, hrep, hφ, hlim, hneed, hroom⟩, -⟩ :=
    id hA
  obtain ⟨hka, hra, ⟨hmpr, hout⟩, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  have hok := hrep.1
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hlh
  obtain ⟨h0, h3, hwl, hhl, h32⟩ := live_facts hok hlh
  have hdom32 := (live_facts hok hlive).2.2.2.2
  have htag := tag_val hok hv
  have hBs : s.regs.r15.toBitVec = a.B := by rw [e15]; exact h15
  have hBw : RdOK s.regs.r15.toBitVec (4 * a.x.img.us.length) := by rw [hBs]; exact hka.1.2.1
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  delta MemA Frm
  xrun hk
  ·
    rename_i h7
    rw [hax, htag] at h7
    obtain ⟨ty, b, rfl⟩ := tag7 h7
    obtain ⟨⟨hty, hty3⟩, ⟨hb, hb3⟩⟩ := WalkPureAux.kids hok.wf hv
    obtain ⟨-, hf⟩ : a.x.img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ a.x.img.us.getD (h + 2) 0 = BitVec.ofNat 32 b :=
      (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1
    have hb32 := (live_facts hok hb).2.2.2.2
    have hty32 := (live_facts hok hty).2.2.2.2
    have hbh := WalkPureAux.lt3 hb3
    xcut (.cnt b (kc + 1))
    · refine ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, ?_, ?_, e8, hb, by lia, ?_⟩
      · rw [hax]; exact ConLecheX86.Prove.Store.unit_val hf hb32
      · rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; lia
      · rw [hlen, piTysP_pi hv (WalkPureAux.lt3 hb3)]; simp only [List.length_cons]; lia
    · delta MemA Frm; xnormt; xsep hm
    · show Rk T (.cnt b (kc + 1)) < Rk T (.cnt h kc)
      simp only [Rk]; have := WalkPureAux.lt3 hb3; lia
  ·
    rename_i h7
    rw [hax, htag] at h7
    have hn7 := tag_ne h7
    have hkc : kc = (piTysP a.σ.store a.a.dom).length := by
      rw [hlen, piTysP_not (not_pi hv hn7)]; rfl
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 96) (by show a.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat; lia)
      rwa [show t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 96 = s.regs.rsp.toBitVec - 8#64 by
        show t.regs.rsp.toBitVec - BitVec.ofNat 64 96 = _; rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    xcallI hop with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨kc, a.a.dom, a.a.d⟩⟩ : IArgs T OpenArgs) (frame := F1)
    case hmem =>
      simp only [IAt]
      rw [KCells_at T.V a.x hBs]
      xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [e14]; exact h14
    case h15 => show s.regs.r15.toBitVec = a.B; exact hBs
    case hregs =>
      refine ⟨hbx, ?_, hcx, hlive⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = a.a.dom
      rw [e8]; simp only [BitVec.toNat_setWidth]; have : t.regs.r8.toBitVec.toNat = a.a.dom := h8; lia
    case hrep => exact hrep
    case htop => exact hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + no + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact e14
      · rw [F7.callEntry_r15]; exact e15
      · iterate 4 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      rw [hkc] at hM1
      cases v with
      | none =>
        have hcrm := crm_none T (a := a) hok.wf hlive hdom32 hM1
        dsimp only [IAt, openOut]
        simp only [emp_sepConj, sepConj_pure_left_comm]
        refine wpS_pure fun hp => ?_
        subst hp
        have hax1 : s1.regs.rax.toBitVec.toNat = 0 := hres1
        have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
        xrun hk
        · xcut (.none σ1 x1 φ1 a.rt)
          · exact ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, hcrm, hrep1', hgeo1, hka1, hext1, hφ1, hext1_pk,
              Nat.le_refl _, hroom1⟩
          · delta MemN Frm; xnormt
            simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
            xsep hm
          · show Rk T (.none σ1 x1 φ1 a.rt) < Rk T (.cnt h kc)
            simp only [Rk]; lia
        · rename_i hz
          exfalso
          exact beq_eq_false_iff_ne.1 hz (BitVec.eq_of_toNat_eq (by rw [hax1]; rfl))
      | some p =>
        obtain ⟨fvs, r⟩ := p
        obtain ⟨hr1, hlr, hfv⟩ := hres1
        dsimp only [IAt, openOut]
        simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_pure fun hp => ?_
        obtain ⟨hdx1, hnf, hrt1', hf32⟩ := hp
        subst hnf
        have hr1 : s1.regs.rax.toBitVec.toNat = r := hr1
        have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
        have hdx1 : s1.regs.rdx.toBitVec = a.rt := hdx1
        have hr0 := (live_facts hrep1'.1 hlr).1
        have hr32 := (live_facts hrep1'.1 hlr).2.2.2.2
        have hcrm := crm_some T (a := a) hok.wf hlive hdom32 hM1 hrep1'.1.wf hlr hr32 hfv hf32
        xrun hk
        · rename_i hz
          exfalso
          rw [hz] at hr1
          exact hr0 hr1.symm
        · xcut (.hd1 ⟨σ1, x1, φ1, rt1, fvs, r⟩ r)
          · refine ⟨⟨htsp, rfl, hkept, e14, e15, hal, hA, hC⟩, ⟨hcrm, hrep1', hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1',
              hroom1, hlr, fun f hf => ⟨hfv f hf, hf32 f hf⟩, by show fvs.length < 2 ^ 32; lia⟩, ?_, ?_, hdx1, hbx, hlr, Nat.le_refl _, rfl⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = r
              simp only [BitVec.toNat_setWidth]; rw [hr1]; lia
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = r
              simp only [BitVec.toNat_setWidth]; rw [hr1]; lia
          · delta MemB Frm; xnormt
            rw [KCells_at T.V x1 hBs] at hm
            xsep hm
          · show Rk T (.hd1 ⟨σ1, x1, φ1, rt1, fvs, r⟩ r) < Rk T (.cnt h fvs.length)
            simp only [Rk]; lia

end ConLecheX86.F2.Prove.F11.Dread.MinorP
