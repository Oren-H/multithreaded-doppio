import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappsCode
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F11.Rapp.TopM

open ConLecheX86.Prove.F11

variable [XHost]

/-! ## The induction on the reservation -/

/-- **`ib_replace_apps_go` at every reservation**, from the step at each reservation `dd` given all smaller ones. -/
theorem rapp_induct {V : Tables2} {dm : Nat}
    (h : ∀ dd, RappBelow V dm dd → (rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go")) :
    ∀ dd, (rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact h dd (fun dd' h' => ih dd' h')

/-! ## The statement -/

theorem pre_eq (V : Tables2) (dm dd : Nat) (x : PTA V) (t : MachineData) :
    (rappTopC V dm dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗
      HsRO t.regs.rdi.toBitVec x.names) := rfl

omit [XHost] in
theorem walkCells_eq (S lim : BitVec 64) (g : BitVec 32) (wbase : BitVec 64) (ws : List (BitVec 64)) :
    WalkCells S lim g wbase ws =
      (((S + 56#64) ↦₆₄ lim) ∗ ((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* ws)) := rfl

/-! ## The stack (closed address facts: `bv_omega` does not terminate in the regions' contexts) -/

omit [XHost] in
theorem sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub16_8 (r : BitVec 64) : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub24_8 (r : BitVec 64) : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub32_8 (r : BitVec 64) : r - 32#64 - 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub40_8 (r : BitVec 64) : r - 40#64 - 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem sub40_8' (r : BitVec 64) : r - 40#64 - 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem toNat_sub48 {r : BitVec 64} (h : 48 ≤ r.toNat) : (r - 48#64).toNat = r.toNat - 48 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem al40 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 40#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem al8 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - 8#64).toNat % 16 = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
/-- The grant of the top: the four pushed words, the pad word, the walk's return slot, the walk's grant `dd`. -/
theorem grant7 (r : BitVec 64) {dd : Nat} (hd : dd + 48 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 48)) (dd + 48) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
          memRegion (r - 48#64 - BitVec.ofNat 64 dd) dd))))) := by
  rw [region_top_split (n := 8) (by lia) hd, show dd + 48 - 8 = dd + 40 by lia,
    region_top_split (r := r - 8#64) (d := dd + 40) (n := 8) (by lia) (by lia),
    show dd + 40 - 8 = dd + 32 by lia, sub8_8,
    region_top_split (r := r - 16#64) (d := dd + 32) (n := 8) (by lia) (by lia),
    show dd + 32 - 8 = dd + 24 by lia, sub16_8,
    region_top_split (r := r - 24#64) (d := dd + 24) (n := 8) (by lia) (by lia),
    show dd + 24 - 8 = dd + 16 by lia, sub24_8,
    region_top_split (r := r - 32#64) (d := dd + 16) (n := 8) (by lia) (by lia),
    show dd + 16 - 8 = dd + 8 by lia, sub32_8,
    region_top_split (r := r - 40#64) (d := dd + 8) (n := 8) (by lia) (by lia),
    show dd + 8 - 8 = dd by lia, sub40_8]

/-- A callee's stack `f` bytes below the entry's. -/
theorem stk_below {D d f : Nat} {r : BitVec 64} (h : StackAt D r) (hf : f + d ≤ D) (hD : D < 2 ^ 64) :
    StackAt d (r - BitVec.ofNat 64 f) := by
  have hr := r.isLt
  have e : ((r - BitVec.ofNat 64 f - BitVec.ofNat 64 d) - (r - BitVec.ofNat 64 D)).toNat = D - f - d := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  exact ⟨h.1.within (by rw [e]; lia), h.2.within (by rw [e]; lia)⟩

/-! ## The callee's post, opened -/

omit [XHost] in
theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

omit [XHost] in
theorem sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure hm; h hφ m hm'

/-! ## The ends -/

omit [XHost] in
theorem af_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  intro h hr; exact ⟨Heap.empty, h, Heap.empty_disjoint h, (Heap.empty_union h).symm, trivial, hr⟩

omit [XHost] in
theorem af_cons {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (SepProp.sepConj_mono_right h) ?_
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- `xaf`: `A₁ ∗ (A₂ ∗ (… ∗ R)) ⊢ anyHeap ∗ R`. -/
local macro "xaf" : tactic => `(tactic| (repeat (first | exact af_base _ | refine af_cons ?_)))

theorem top_end {V : Tables2} {dm dd : Nat} {x : PTA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (rappTopC V dm dd).Outcome (dd + 48) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem top_ret {V : Tables2} {dm dd : Nat} {x : PTA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hd : dd + 48 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ConLecheX86.F2.Prove.F11.Replace.rapp x.names t.regs.rdx.toBitVec.toNat 0 t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 48)) (dd + 48) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ HsRO t.regs.rdi.toBitVec x.names) ∗ R)) :
    (rappTopC V dm dd).Outcome (dd + 48) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hres)))))

/-! ## The cut table -/

inductive Cut | entry | run (g : BitVec 32) (ws : List (BitVec 64))

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (dm dd : Nat) (x : PTA V) (t : MachineData) : Prop :=
  t.df = false ∧ (rappTopC V dm dd).args x t ∧ (rappTopC V dm dd).acc x t ∧ StackOK (dd + 48) t ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 48 < 2 ^ 64

/-- The walk's memo at the cut's generation and area (after walk_begin). -/
def Begun {V : Tables2} (x : PTA V) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ws.length = aWords ∧
    MemoOK (RappP x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st) rappKind g ws ∧
    StampsLe g ws ∧ ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws g ws

def cuts (V : Tables2) (dm dd : Nat) (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_replace_apps"
    | .run .. => "ib_replace_apps__run"
  pre
    | .entry => fun s => s = t ∧ TFacts V dm dd x t
    | .run g ws => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ TFacts V dm dd x t ∧ Begun x t g ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 48)) (dd + 48) ∗
        ((rappTopC V dm dd).pre x t.noMem ∗ R))
    | .run g ws => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ g) ∗
        ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws) ∗
        HsRO s.regs.rdi.toBitVec x.names ∗ R)
  meas
    | .entry => fun _ => 1
    | .run .. => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RappsCode.code k)
    (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm dd x R ra t).Region ((rappTopC V dm dd).Outcome (dd + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hsi, hdx, hcs, h8, hdec, hlen, hwb, hsl, hlim, hfam, h48⟩,
    ⟨hacc, hvacc, h56, h532, h928, hwacc⟩, hstk, hal, hdd⟩ := id hF
  rw [pre_eq, walkCells_eq, grant7 _ hdd]
  xrun hk
  ·
    have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at h4; lia
    have hb := memo_bump hsl hnc
    xcut (.run (x.gen + 1#32) x.ws)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF, hlen,
        hb.1 _ rappKind (by decide), hb.2.1, fun k hk _ => LiveFrom.bump hk hsl hnc⟩
    · xsep hm
  ·
    have hwr := memo_wrap hlen
    xcallHe hw with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ HsRO s.regs.rdi.toBitVec x.names ∗ R
    case hd => lia
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      rw [sub8_8']
      xent
    case hal => exact al8 hal
    case hdf => exact hdf
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, h532, h928⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [sub8_8']
      exact stk_below hstk (by lia) hdd
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', hdx', hcx', h8', -⟩ := hres
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hdi' hsi' hdx' hcx' h8'
      simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.run 1#32 (clearStamps x.ws))
      · exact ⟨rfl, hdi', hsi', hdx', hcx', h8', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
          (length_clearStamps _).trans hlen, hwr.1 _ rappKind (by decide), hwr.2.1,
          fun k hk _ => LiveFrom.wrap hk hlen⟩
      · rw [hdi']
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_run {V : Tables2} {dm dd k : Nat} (hk : XInfixAt RappsCode.code k)
    (hgo : (rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go"))
    (x : PTA V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (cuts V dm dd x R ra t).Region ((rappTopC V dm dd).Outcome (dd + 48) x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hdx, hcx, h8, hsaved, hdf, hkept, hF, hB⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hsit, hdxt, hcst, h8t, hdec, hlen, hwb, hsl, hlim, hfam, h48⟩,
    ⟨hacc, hvacc, h56, h532, h928, hwacc⟩, hstk, hal, hdd⟩ := id hF
  obtain ⟨hwl, hmemo, hsg, hlive⟩ := id hB
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 8) (n := 8) (by lia) (by lia)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 16) (n := 8) (by lia) (by lia)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 24) (n := 8) (by lia) (by lia)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := by
    rw [hsp]; exact StackOK.wr hstk (by lia) (j := 32) (n := 8) (by lia) (by lia)
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = t.regs.r8.toBitVec.toNat := by
    rw [h8]; exact zext32 h8t
  xrun hk
  xcallHe hgo with (⟨x.st, x.img, x.vi, x.names, t.regs.rdx.toBitVec.toNat, t.regs.rcx.toBitVec.toNat, ws,
    x.wbase, g, x.lim⟩ : PA V) (frame := Fg)
  case Fg =>
    exact ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ R
  case hd => lia
  case hmem =>
    simp only [rgoC, PCells, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [sub40_8']
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    rw [hsp]; exact al40 hal
  case hdf => exact hdf
  case hargs =>
    simp only [rgoC, PEntry, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, by rw [hsi]; exact hsit, by rw [hdx]; exact zext32 hdxt, hdxt, by rw [hcx],
      by rw [← hsit]; exact hcst, hwl, hwb, hmemo, hsg, hlim, ?_⟩, ?_, ?_⟩
    · intro hl
      have e : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by
        rw [hsp, sub40_8', toNat_sub48 h48]
      rw [e] at hl ⊢
      have := hfam (by lia)
      lia
    · rw [hrdi]; exact h8t
    · rw [hrdi]; exact hdec
  case hacc =>
    simp only [rgoC, PAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, h56, h532, h928, hwacc⟩
  case hstk =>
    show StackAt dd (s.regs.rsp.toBitVec - 40#64 - 8)
    rw [hsp, sub40_8']
    exact stk_below hstk (by lia) hdd
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (top_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
  case hret =>
    intro s' _
    simp only [rgoC]
    refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun ws' =>
      wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hst', hlive'⟩ := hφ
    have hr32 : RdOK (s.regs.rsp.toBitVec - 32#64) 8 := by
      rw [hsp]; exact StackOK.rd hstk hdd (j := 32) (n := 8) (by lia) (by lia)
    have hr24 : RdOK (s.regs.rsp.toBitVec - 24#64) 8 := by
      rw [hsp]; exact StackOK.rd hstk hdd (j := 24) (n := 8) (by lia) (by lia)
    have hr16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := by
      rw [hsp]; exact StackOK.rd hstk hdd (j := 16) (n := 8) (by lia) (by lia)
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by
      rw [hsp]; exact StackOK.rd hstk hdd (j := 8) (n := 8) (by lia) (by lia)
    have hr0 : RdOK s.regs.rsp.toBitVec 8 := by
      rw [hsp]; exact StackOK.ret hstk hdd
    xrun hk
    xend
    simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr' hst' hlive'
    rw [hrdi] at hrun
    refine top_ret st' img' vi' g ws' hdd ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr', hlen', hst',
        fun k hk' hne => (hlive k hk' hne).trans (hlive' k hk' hne)⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [← hsp, grant7 _ hdd, ← h14, ← h15, ← hdi]
      simp only [PCells, WalkCells] at hm
      replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
      simp only [WalkCells]
      xsep hm

/-! ## The top -/

/-- **`ib_replace_apps` meets `rappTopC`** (its last argument fact `48 ≤ rsp` is needed:
without it the statement is false, see the module header). -/
theorem rapp_top_meets_code {k : Nat} (hk : XInfixAt RappsCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RappCallees V dm) (hgo : (rgoC V dm dd).Meets dd (Kraken.Labels.label! "ib_replace_apps_go")) :
    (rappTopC V dm dd).Meets (dd + 48) (Kraken.Labels.label! "ib_replace_apps") := by
  rcases Nat.lt_or_ge (dd + 48) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk hc.wrap x R ra t
      | .run g ws => r_run hk hgo x R ra t g ws) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.F11.Rapp.TopM
