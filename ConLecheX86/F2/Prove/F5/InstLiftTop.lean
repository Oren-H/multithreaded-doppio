import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F5.InstLiftGoC
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.F5.InstLift
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift

/-! ## The model's top level -/

/-- The cells decode: the values decode (`VsOK`). -/
theorem vsOK_of_cells {st : Store} {cs : List (BitVec 32)} (h : ∀ c ∈ cs, (st.decodeE c.toNat).isSome) :
    VsOK st (valsOf cs) := by
  intro i hi
  simp only [valsOf, List.getElem_toArray, List.getElem_map]
  exact h _ (List.mem_reverse.mp (List.getElem_mem _))

theorem il_cut {st : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs) {e : Handle} {d : Nat}
    (hc : lbrCut st e d = true) : instLiftWF2 memoAlways st e vs d = some (e, st) := by
  rw [instLiftW_eq_ilw memoAlways hwf hvs, if_pos hc]

theorem il_go {st st' : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs) {e r : Handle} {d : Nat}
    (hc : lbrCut st e d = false) (hd : d < satLbr) (h : ilw vs e d st = some (r, st')) :
    instLiftWF2 memoAlways st e vs d = some (r, st') := by
  rw [instLiftW_eq_ilw memoAlways hwf hvs, if_neg (by simp [hc]), if_pos hd, h]

/-! ## Helpers -/

theorem il_sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem il_wpS_openE [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := il_sat_openE hm; h a m hm'

theorem il_sat_pure {φ : Prop} {A B C F : SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F)) : φ ∧ m ⊨ A ∗ B ∗ (C ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

theorem il_wpS_pure [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) :=
  fun m hm => let ⟨hφ, hm'⟩ := il_sat_pure hm; h hφ m hm'

theorem il_any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem il_any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact il_any_frame hm

/-- The cutoff at the cursor `d` (any `d`), read from the header's range field. -/
theorem il_lbrCut_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle}
    (hd : (st.decodeE c).isSome) (d : Nat) :
    lbrCut st c d = (decide ((img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 < satLbr) &&
      decide ((img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 ≤ d)) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have h := ConLecheX86.F2.Prove.Walk.LiftGo.range_half hok hv
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us c) 16 16 =
      (img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 := by
    simp only [ConLecheX86.Prove.Store.fld, ConLecheX86.Prove.Store.hdrAt, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (img.us.getD c 0).isLt (by decide))]
  rw [lbrCut, ← h, e]

theorem il_fld_r8 (w : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16)))).toNat = w.toNat / 2 ^ 16 % 2 ^ 16 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem il_zext_rdi {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

theorem il_cut_false {a d : Nat} (h : ¬ a < 65535 ∨ d < a) : (decide (a < satLbr) && decide (a ≤ d)) = false := by
  unfold satLbr; rcases h with h | h <;> simp <;> omega

theorem il_cut_true {a d : Nat} (h1 : a < 65535) (h2 : a ≤ d) : (decide (a < satLbr) && decide (a ≤ d)) = true := by
  unfold satLbr; simp; omega

theorem il_ult_eq {a b : BitVec 64} {v : Bool} (h : a.ult b = v) : decide (a.toNat < b.toNat) = v := h

theorem il_grant3 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗
        memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by omega) hdd]
  rw [region_top_split (r := r - BitVec.ofNat 64 8) (d := dd - 8) (n := 8) (by omega) (by omega)]
  rw [show dd - 8 - 8 = dd - 16 by omega]

theorem il_sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by bv_omega

theorem il_sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := by bv_omega

theorem il_rdx_eq {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; omega)]

/-- The two halves of a cell joined from two words: the lower one. -/
theorem il_app_lo (a b : BitVec 32) : (a ++ b).extractLsb' 0 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
  have hb := b.isLt
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb a.toNat]
  omega

/-- The two halves of a cell joined from two words: the upper one. -/
theorem il_app_hi (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb a.toNat]
  omega

/-- The entry's grant `dd + 16` below `r`: the pad word, the callee's return cell, the callee's grant `dd`. -/
theorem il_grant (r : BitVec 64) {dd : Nat} (hdd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗
        memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 dd) dd) := by
  have h := il_grant3 r (dd := dd + 16) (by omega) hdd
  rw [show dd + 16 - 16 = dd by omega] at h
  exact h

/-- The callee's stack at a call 16 bytes below the entry (`subq $8, %rsp; callq`). -/
theorem il_call16 [XHost] {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (hd : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- The callee's stack at a call from `t.rsp - 8`. -/
theorem il_stk_call [XHost] {dd d : Nat} {t : MachineData} (h : StackOK (dd + 16) t) (hdd : dd + 16 < 2 ^ 64)
    (hd : d ≤ dd) : StackAt d (t.regs.rsp.toBitVec - 8#64 - 8) := by
  rw [il_sub8_8']
  have h' := il_call16 (d := dd) h hdd
  exact StackAt.mono h' hd (by omega)

/-! ## Outcomes -/

/-- The cells of the walk, the range and the two state words (the last part of `instLiftC`'s pre and post). -/
def TopCells {V : Tables2} (S a : BitVec 64) (x : Args V) (w1 w2 : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) : SepProp :=
  LiftCells S x.lim gen x.wbase ws ∗ (X86WP.Heap.pointsToWords32 a x.cs) ∗ ((S + 472#64) ↦₆₄ w1) ∗
    ((S + 480#64) ↦₆₄ w2)

variable [XHost]

theorem il_exh {V : Tables2} {m dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (instLiftC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

theorem il_ret {V : Tables2} {m dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (n1 n2 : BitVec 64)
    (hd : dd + 16 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLiftWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat (valsOf x.cs) t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen x.ws gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        TopCells t.regs.r14.toBitVec (rangeAt t) x n1 n2 gen' ws') ∗ R)) :
    (instLiftC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right n1
      (Entails.sepExists_right n2 (SepProp.pure_intro hres)))))))

/-! ## The cut table -/

inductive Cut | entry | go | begun (g : BitVec 32) (ws : List (BitVec 64))

/-- The entry's facts, at every cut. -/
def Facts (V : Tables2) (m dd : Nat) (x : Args V) (t : MachineData) : Prop :=
  t.df = false ∧ (instLiftC V m dd).args x t ∧ (instLiftC V m dd).acc x t ∧ StackOK (dd + 16) t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 16 < 2 ^ 64

/-- Past the entry: `e` not cut at `d`. -/
def Live {V : Tables2} (x : Args V) (t : MachineData) : Prop :=
  lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false

/-- The registers at `go` and `begun`: as at the entry. -/
def AtEntry (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

def cuts (V : Tables2) (m dd : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "inst_lift"
    | .go => "inst_lift__go"
    | .begun _ _ => "inst_lift__begun"
  pre
    | .entry => fun s => s = t ∧ Facts V m dd x t
    | .go => fun s => AtEntry t s ∧ Facts V m dd x t ∧ Live x t
    | .begun g ws => fun s => AtEntry t s ∧ Facts V m dd x t ∧ Live x t ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧
        ws.length = aWords ∧ MemoOK (ILiftP (valsOf x.cs) x.st) ilKind g ws ∧ StampsLe g ws ∧ 1 ≤ g.toNat ∧
        ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen x.ws g ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗ ((instLiftC V m dd).pre x t.noMem ∗ R))
    | .go => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          TopCells s.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 x.gen x.ws) ∗ R))
    | .begun g ws => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          TopCells s.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 g ws) ∗ R))
  meas
    | .entry => fun _ => 3
    | .go => fun _ => 2
    | .begun _ _ => fun _ => 1

theorem instLiftC_pre (V : Tables2) (m dd : Nat) (x : Args V) (t : MachineData) :
    (instLiftC V m dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ TopCells t.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 x.gen x.ws) :=
  rfl

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {m dd : Nat} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k)
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  rw [instLiftC_pre]
  simp only [TopCells, LiftCells, StoreCells2, HotCells]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok hdec
  have hfld := il_lbrCut_fld hok hdec s.regs.rcx.toBitVec.toNat
  rw [← il_fld_r8] at hfld
  have hrax := il_zext_rdi hrdi
  have hvs := vsOK_of_cells hcs
  xrun hk
  ·
    have h1 := il_ult_eq (by assumption :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = false)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false := by
      rw [hfld]; apply il_cut_false; left
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod] at h1; omega
    xcut .go
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm
  ·
    have h2 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false := by
      rw [hfld]; apply il_cut_false; right
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reduceMod] at h2; omega
    xcut .go
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm
  ·
    have h1 := il_ult_eq (by assumption :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = true)
    have h2 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = false)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = true := by
      rw [hfld]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod] at h1 h2
      exact il_cut_true h1 (Nat.le_of_not_lt h2)
    xend
    refine il_ret x.st x.img x.vi x.gen x.ws x.o1 x.o2 hdd rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨?_, hok, hvok, hvacc, Grow2.refl _, hwl, hsl, fun k _ _ _ => LiveFrom.refl k _ _⟩ ?_
    · rw [il_cut hok.wf hvs hcut]; exact congrArg (fun v => some (v, x.st)) hrax.symm
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {m dd : Nat} (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  rw [il_grant _ hdd]
  simp only [TopCells, LiftCells, StoreCells2, HotCells]
  xrun hk
  ·
    xend
    exact il_exh ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ (il_any_absorb (il_any_absorb (il_any_frame hm)))
  ·
    have h1 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = true)
    have hcx' : t.regs.rcx.toBitVec.toNat < satLbr := by
      rw [← hcx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; unfold satLbr; omega
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; omega
    have hb := memo_bump hsl hnc
    xcut (.begun (x.gen + 1#32) x.ws)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL, hcx', hwl, hb.1 _ _ (by decide), hb.2.1,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, fun k hk _ _ => LiveFrom.bump hk hsl hnc⟩
    · rw [il_grant _ hdd, il_sub8_8]
      simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm
  ·
    have h1 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = true)
    have hcx' : t.regs.rcx.toBitVec.toNat < satLbr := by
      rw [← hcx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; unfold satLbr; omega
    have hwr := memo_wrap hwl
    xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        X86WP.Heap.pointsToWords32 (rangeAt t) x.cs ∗ ((s.regs.r14.toBitVec + 472#64) ↦₆₄ x.o1) ∗
        ((s.regs.r14.toBitVec + 480#64) ↦₆₄ x.o2) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ R
    case hd => omega
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj, StoreCells2, HotCells]
      rw [il_sub8_8']
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hwl, hwb⟩
    case hacc => exact ⟨hwacc, hwS.sub 532 4 (by omega), RdOK.of_wr (hwS.sub 928 8 (by omega))⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact il_stk_call hstk hdd (Nat.zero_le _)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', hdx', hcx'', -, -⟩ := hres
      simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.begun 1#32 (clearStamps x.ws))
      · exact ⟨⟨hsp, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hcx''.trans hcx, hsaved, rfl, hkept⟩,
          hF, hL, hcx', (length_clearStamps _).trans hwl, hwr.1 _ _ (by decide), hwr.2.1,
          by decide, fun k hk _ _ => LiveFrom.wrap hk hwl⟩
      · rw [il_grant _ hdd, il_sub8_8]
        simp only [TopCells, LiftCells, StoreCells2, HotCells]
        simp only [StoreCells2, HotCells] at hm
        xsep hm

/-- The walk call's arguments (the bumped generation `g`, the area `ws`, the range ending at `rsi`). -/
def gArgs {V : Tables2} (x : Args V) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) : GoArgs V :=
  ⟨x.st, x.img, x.vi, ws, x.wbase, ⟨g, g⟩, x.lim, x.cs, t.regs.rsi.toBitVec⟩

omit [XHost] in
/-- The range's address, from the two registers, in the walk's form. -/
theorem il_range_eq {t : MachineData} {n : Nat} (h : t.regs.rdx.toBitVec.toNat = n) :
    rangeAt t = t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * n) := by
  have e := il_rdx_eq h
  simp only [rangeAt, e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := t.regs.rdx.toBitVec.isLt
  rw [← h]; omega

set_option maxHeartbeats 4000000 in
theorem r_begun {V : Tables2} {m dd : Nat}
    (hgo : (instLiftGoC V m dd).Meets dd (Kraken.Labels.label! "inst_lift_go")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (ws : List (BitVec 64)) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) (.begun g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL, hcx', hwl, hmi, hsg, hg1, hlive⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl0, hwb, hsl, hlim48, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hra := il_range_eq hlen.symm
  have hdxv : t.regs.rdx.toBitVec = BitVec.ofNat 64 x.cs.length := il_rdx_eq hlen.symm
  have hr' : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by
    rw [hsp]; bv_omega
  have e484 : s.regs.r14.toBitVec + 480#64 + 4#64 = s.regs.r14.toBitVec + 484#64 := by bv_omega
  rw [il_grant _ hdd]
  simp only [TopCells, LiftCells, StoreCells2, HotCells, pointsTo64_halves (s.regs.r14.toBitVec + 480#64), e484]
  xrun hk
  ·
    xend
    exact il_exh ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ (il_any_absorb (il_any_absorb (il_any_frame hm)))
  have hk32 : x.cs.length < 2 ^ 32 := by
    have h0 : (s.regs.rdx.toBitVec >>> 32).toNat = 0 := by
      have h : s.regs.rdx.toBitVec >>> 32 = 0#64 := by assumption
      rw [h]; rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdx, ← hlen] at h0
    omega
  have h480 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 x.cs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdx, hlen]
  xcallHe hgo with (gArgs x t g ws) (frame := Fp)
  case Fp => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R)
  case hd => omega
  case hmem =>
    simp only [instLiftGoC, gArgs, ILCells, ILRange, LiftCells, StoreCells2, HotCells, callEntry, MachineData.noMem,
      Reg64s.get64, Reg64s.set64]
    rw [il_sub8_8', ← hra, ← h480, ← hsi]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [instLiftGoC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hcx]; exact Or.inl hcx',
      by rw [hdi, hcx]; exact hL, ⟨htop, hk32⟩, hcs, hwl, hwb, hmi, ⟨hsg, hg1, Nat.le_refl _⟩, hlim48, ?_⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by omega)
    omega
  case hacc =>
    simp only [instLiftGoC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hacc', by rw [h14]; exact hvacc, hwacc, ?_⟩
    rw [← hra]; exact hracc
  case hstk =>
    show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [hsp]; exact il_stk_call hstk hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (il_exh (GiveUpAt.trans (t := t) hends h14 h15 hkept)
      (il_any_absorb (il_any_absorb hm'))))
  case hret =>
    intro s' _
    simp only [instLiftGoC]
    refine il_wpS_openE fun st' => il_wpS_openE fun img' => il_wpS_openE fun vi' => il_wpS_openE fun gen' =>
      il_wpS_openE fun ws' => il_wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmo', hsl', hlv'⟩ := hφ
    have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
    xrun hk
    xend
    simp only [gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr hlv'
    rw [hdi, hcx] at hrun
    refine il_ret st' img' vi' gen'.walk ws' t.regs.rsi.toBitVec (gen'.own ++ BitVec.ofNat 32 x.cs.length) hdd ?_ rfl
      hsaved hkept
      ⟨il_go hok.wf (vsOK_of_cells hcs) hL hcx' hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr, hlen', hsl'.1,
        fun k a b c => (hlive k a b c).trans (hlv' k a b c)⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [← hsp, ← h14, ← h15, il_grant _ hdd, il_sub8_8, hra]
      simp only [TopCells, LiftCells, StoreCells2, HotCells, pointsTo64_halves (s.regs.r14.toBitVec + 480#64), e484,
        il_app_lo, il_app_hi]
      simp only [instLiftGoC, gArgs, ILCells, ILRange, LiftCells, StoreCells2, HotCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64] at hm
      xsep hm

/-! ## The contract is met -/

/-- **`inst_lift` meets its contract** at the reservation `dd + 16`, on every host that holds its code at `k`,
when the walk meets `instLiftGoC V m dd` at `dd` and `walk_wrap` meets `wrapC`. -/
theorem instLift_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) {V : Tables2} {m dd : Nat}
    (hgo : (instLiftGoC V m dd).Meets dd (Kraken.Labels.label! "inst_lift_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    exact (cuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .go => r_go hwrap hk x R ra t
      | .begun g ws => r_begun hgo hk x R ra t g ws) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

theorem instLift_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.inst_lift k) {V : Tables2} {m dd : Nat}
    (hgo : (instLiftGoC V m dd).Meets dd (Kraken.Labels.label! "inst_lift_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift") :=
  instLift_meets_code (ConLecheX86.F2.Prove.F5.InstLiftCode.top_infix hk) hgo hwrap

end ConLecheX86.F2.Prove.F5.InstLift
