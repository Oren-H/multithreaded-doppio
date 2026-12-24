import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F10.B3Canon
import ConLecheX86.Prove.Env.Lit
import ConLecheX86.Prove.F11.Leaf.CtorResidModel
import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.NestOccGo
import ConLecheX86.Prove.F11.Cells233
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- Closing an existential with its pure part again. -/
theorem ex_pure_intro {α : Type} {φ : α → Prop} {Q : α → SepProp} (a : α) (h : φ a) :
    Q a ⊢ ∃∗ y, ⌜φ y⌝ ∗ Q y :=
  Entails.sepExists_right a (pure_intro h)

theorem end_any {m : DataMem} {P Q X : SepProp} (hm : m ⊨ P) (he : P ⊢ Q ∗ X) : m ⊨ anyHeap ∗ Q :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A slot the text fills from a register holds the ghost's number: `Slots` names the word
`BitVec.ofNat 64 n`, the stepped state names the register, and the contract ties the two by `.toNat`. -/
theorem ofNat64_toNat {v : BitVec 64} {n : Nat} (h : v.toNat = n) : BitVec.ofNat 64 n = v := by
  subst h
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat]
  have := v.isLt
  lia

/-- **The hole word of the frame** (`Slots`' word 7, `nestCont`:1165 `ctx.hiAt prog.length`): the text adds the
two halves of the NCTX's word 0 (`NC_K` = `|names|`, `NC_NP` = `nP`) and the PROG's count word, each loaded
32-bit and zero-extended, and the sum is the model's `hiAt` because the three parts fit in a word
(`ncSig.regs`' last conjunct). -/
theorem hp_slot {w pw : BitVec 64} {nm nP np : Nat}
    (hn : (BitVec.setWidth 32 w).toNat = nm) (hP : (BitVec.setWidth 32 (w >>> 32)).toNat = nP)
    (hw : pw.toNat = np) (hb : nP + nm + np < 2 ^ 64) :
    BitVec.ofNat 64 (nP + nm + np)
      = pw + (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))) := by
  have e0 : w >>> 0 = w := by simp
  rw [e0]
  have b1 : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = nm := by
    have h1 : (BitVec.setWidth 32 w).toNat < 2 ^ 32 := (BitVec.setWidth 32 w).isLt
    rw [BitVec.toNat_setWidth, hn]
    lia
  have b2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = nP := by
    have h2 : (BitVec.setWidth 32 (w >>> 32)).toNat < 2 ^ 32 := (BitVec.setWidth 32 (w >>> 32)).isLt
    rw [BitVec.toNat_setWidth, hP]
    lia
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_add, b1, b2, hw]
  lia

/-! ## The frame: 104 bytes below the entry's `rsp`, nine slot words -/

theorem frame104 [XHost] {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 72 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 104#64).toNat - lo.toNat))))) :=
  frame4 (m := 72) h

/-- The 72 slot bytes as nine words' bytes. -/
theorem region72 [XHost] (a : BitVec 64) :
    memRegion a 72 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ (memRegion (a + 32#64) 8 ∗ (memRegion (a + 40#64) 8 ∗
        (memRegion (a + 48#64) 8 ∗ (memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 8))))))) := by
  have s1 := memRegion_split a 8 64 (by lia)
  have s2 := memRegion_split (a + 8#64) 8 56 (by lia)
  have s3 := memRegion_split (a + 16#64) 8 48 (by lia)
  have s4 := memRegion_split (a + 24#64) 8 40 (by lia)
  have s5 := memRegion_split (a + 32#64) 8 32 (by lia)
  have s6 := memRegion_split (a + 40#64) 8 24 (by lia)
  have s7 := memRegion_split (a + 48#64) 8 16 (by lia)
  have s8 := memRegion_split (a + 56#64) 8 8 (by lia)
  have a1 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a4 : a + 32#64 + BitVec.ofNat 64 8 = a + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a5 : a + 40#64 + BitVec.ofNat 64 8 = a + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a6 : a + 48#64 + BitVec.ofNat 64 8 = a + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a7 : a + 56#64 + BitVec.ofNat 64 8 = a + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8
  rw [a1] at s2; rw [a2] at s3; rw [a3] at s4; rw [a4] at s5; rw [a5] at s6; rw [a6] at s7; rw [a7] at s8
  rw [s1, s2, s3, s4, s5, s6, s7, s8]

/-! ## The two read-only records, opened at their witnesses -/

variable (T : TierI) [XHost]

/-- `NctxFix`'s body at a witness `cw`. -/
def NctxOpen (x : IArgs T NCA) (cw : List (BitVec 64)) : SepProp :=
  (x.a.C ↦₆₄ᵣ* cw) ∗ HsRO (cw.getD 1 0#64) x.a.ctx.names ∗ LpsRO (cw.getD 2 0#64) x.a.ctx.lps ∗
    HsRO (cw.getD 4 0#64) x.a.ctx.params ∗ NsRO (cw.getD 5 0#64) x.a.ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (x.a.ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) x.a.nh

/-- `ProgRO`'s body at a witness `pw`. -/
def ProgOpen (x : IArgs T NCA) (pw : BitVec 64) : SepProp :=
  (x.a.P ↦₆₄ᵣ pw) ∗ HolesNRO (x.a.P + 8#64) x.a.prog

/-- `Lent` with the two read-only records opened. -/
def LentOpen (x : IArgs T NCA) (A : BitVec 64) (cw : List (BitVec 64)) (pw : BitVec 64) : SepProp :=
  NctxOpen T x cw ∗ ProgOpen T x pw ∗ ArgsOpen T x A ∗ NsCells x.a.C x.a.ns

/-- `BodyMem` with the two read-only records opened. -/
def BodyMemOpen (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (extra : SepProp) (cw : List (BitVec 64)) (pw : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φi false ∗ IbRoom x.S x.rb g.rti x.rl ∗
      LentOpen T x g.A cw pw ∗
      Slots T x (t.regs.rsp.toBitVec - 104#64) g.A g.nPc (hpOf T x) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ extra ∗ Saved t ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)

theorem bodyMemOpen_fold {nd : Nat} {x : IArgs T NCA} {t : MachineData} {ra : Int64} {R : SepProp} {g : Mid T}
    {extra : SepProp} {cw : List (BitVec 64)} {pw : BitVec 64}
    (hc : NctxOpen T x cw ⊢ NctxFix x.a.C x.a.ctx x.a.nh)
    (hp : ProgOpen T x pw ⊢ ProgRO x.a.P x.a.prog) :
    BodyMemOpen T nd x t ra R g extra cw pw ⊢ BodyMem T nd x t ra R g extra := by
  simp only [BodyMemOpen, BodyMem, LentOpen, Lent]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (sepConj_mono hc (sepConj_mono_left hp))))))))

theorem bodyMem_extra_mono {nd : Nat} {x : IArgs T NCA} {t : MachineData} {ra : Int64} {R : SepProp}
    {g : Mid T} {E1 E2 : SepProp} (h : E1 ⊢ E2) :
    BodyMem T nd x t ra R g E1 ⊢ BodyMem T nd x t ra R g E2 := by
  simp only [BodyMem]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left h)))))))))

theorem cts_region {Loc : BitVec 64 → List Handle → Prop} {rt rt' c : BitVec 64}
    {cs : List (CValH × Nat)} :
    CtsOut Loc rt rt' c cs ⊢ memRegion rt (rt'.toNat - rt.toNat) := by
  unfold CtsOut
  refine sepExists_elim fun cw => pure_elim fun hp => ?_
  obtain ⟨-, -, hrc, hcr⟩ := hp
  have hr' := rt'.isLt
  have hcl := c.isLt
  have hlen : (BitVec.ofNat 64 cs.length :: cw).length = cw.length + 1 := by
    simp only [List.length_cons]
  have e1 : memRegion rt (rt'.toNat - rt.toNat) =
      memRegion rt (c.toNat - rt.toNat) ∗ memRegion c (rt'.toNat - c.toNat) := by
    have e := memRegion_split rt (c.toNat - rt.toNat) (rt'.toNat - c.toNat) (by lia)
    have ea : rt + BitVec.ofNat 64 (c.toNat - rt.toNat) = c := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by lia : c.toNat - rt.toNat < 2 ^ 64)]
      lia
    rw [ea, show c.toNat - rt.toNat + (rt'.toNat - c.toNat) = rt'.toNat - rt.toNat from by lia] at e
    exact e
  have e2 : memRegion c (rt'.toNat - c.toNat) =
      memRegion c (8 + 8 * cw.length) ∗
        memRegion (c + BitVec.ofNat 64 (8 + 8 * cw.length))
          (rt'.toNat - (c.toNat + 8 + 8 * cw.length)) := by
    have e := memRegion_split c (8 + 8 * cw.length) (rt'.toNat - (c.toNat + 8 + 8 * cw.length)) (by lia)
    rw [show 8 + 8 * cw.length + (rt'.toNat - (c.toNat + 8 + 8 * cw.length)) = rt'.toNat - c.toNat
      from by lia] at e
    exact e
  rw [e1, e2]
  refine sepConj_mono (entails_refl _) (sepConj_mono ?_ (entails_refl _))
  have hw := ConLecheX86.Prove.F11.Cells233.words64_region (BitVec.ofNat 64 cs.length :: cw) c (by
    rw [hlen]; lia)
  rwa [hlen, show 8 * (cw.length + 1) = 8 + 8 * cw.length from by lia] at hw

/-! ## `IsNameN` of a const node's name -/

/-- **The name of a live const node is a NAME node of the store.** `ib_nest_container`'s `regs` asks `IsNameN σ.store C` of the handle in `rdi`; the entry reads it
out of the head node, of which the contract knows only `viewE? hd = some (.const n us)`.  The chain:
`decodeE_isSome_of_view`, `decodeE_const_view` and `isN_of_decodeN'`. -/
theorem isNameN_of_const {st : Store} (hwf : st.WF) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) : IsNameN st n := by
  obtain ⟨e, hd⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  obtain ⟨nn, ls, -, -, -, hn, -⟩ := ConLecheX86.Prove.F10.B3.decodeE_const_view hv hd
  exact ConLecheX86.Prove.Env.LitRes.isN_of_decodeN' hn

/-! ## The precondition, written out -/

theorem pre_eq (nd : Nat) (x : IArgs T NCA) (t : MachineData) :
    (ncC T nd).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗
      ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ ArgsOwn x.a.D x.a.A x.a.args) ∗
        NsCells x.a.C x.a.ns) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) := rfl

/-! ## The region -/

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt contCode k) (nd ndc : Nat) (hnd : 112 + ndc ≤ nd)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (hct : (nestContainerC T L ndc).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk, hnr⟩ := hpre
  obtain ⟨⟨h14, h15, hregs, hrep, hφt, hlim, hneedx, hroom⟩, hW⟩ := id hargs
  obtain ⟨hdiC, hsiF, hdxP, hcxK, hr8H, hr9D, hhdv, hlive, hhp64⟩ := id hregs
  obtain ⟨hka, hra, hnsacc, harea⟩ := id hacc
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneedx
  have hS : s.regs.r14.toBitVec = x.S := h14
  have hB : s.regs.r15.toBitVec = x.B := h15
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hka.1.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [hB]; exact hka.1.2.1
  have hrl := s.regs.rsp.toBitVec.isLt
  have h104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 112) (by lia)
  rw [pre_eq]
  simp only [NctxFix]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun cw => wpS_pureL fun hcw => ?_
  simp only [ProgRO]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun pw => wpS_pureL fun hpw => ?_
  simp only [ArgsOwn]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_pureL fun hA => ?_
  rw [← hsp', frame104 (by lia), region72]
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
  obtain ⟨hcwlen, hcwn, hcwnP, hcwp, hcwni, hcwfo, hcwho, hcwlps, hcwso, hcwlv, hcwbd, hcwpg,
    hcwrd⟩ := hcw
  obtain ⟨hpwv, hpwrd⟩ := hpw
  obtain ⟨hAlen, hAlt, hArdD, hArdA⟩ := hA
  have hCr : RdOK s.regs.rdi.toBitVec 88 := by rw [hdiC]; exact hcwrd
  have hPr : RdOK s.regs.rdx.toBitVec 8 := by rw [hdxP]; exact hpwrd
  have hDr : RdOK s.regs.r9.toBitVec 16 := by rw [hr9D]; exact hArdD
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := hBw
  rw [← h14, ← h15, ← hdiC, ← hdxP, ← hr9D]
  have hlvhd : LiveE x.σ.store x.a.hd := Option.isSome_iff_exists.2 ⟨_, hhdv⟩
  obtain ⟨-, hfields, -, hhdU, hhd32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 hhdv
  have hhdU' : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd x.a.hd 8) x.x.img.us.length := hhdU
  have hwf0 : x.σ.store.WF := hrep.1.wf
  obtain ⟨hnlt0, huslt0⟩ := ConLecheX86.Prove.F11.NestOccGo.const_name_lt hwf0 hhdv
  have hn32' : x.a.n < 2 ^ 32 := Nat.lt_trans hnlt0 hhd32
  have hus32' : x.a.us < 2 ^ 32 := Nat.lt_trans huslt0 hhd32
  obtain ⟨hu2, -⟩ := ConLecheX86.Prove.Store.u64At_pack hfields hn32' hus32'
  have hr8b : s.regs.r8.toBitVec.toNat + 2 < x.x.img.us.length := by rw [hr8H]; lia
  have hrdi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r8.toBitVec.toNat + 2) 0#32)).toNat = x.a.n := by
    rw [hr8H]; exact ConLecheX86.Prove.Store.unit_val hu2 hn32'
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, sepConj_emp]
  xnormt
  xrun hk
  · xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h140, h150, hdf, hkept⟩, end_any hm (by xent)⟩
  · xrun hk
    have hwf : x.σ.store.WF := hrep.1.wf
    obtain ⟨hnlt, huslt⟩ := ConLecheX86.Prove.F11.NestOccGo.const_name_lt hwf hhdv
    have hn32 : x.a.n < 2 ^ 32 := Nat.lt_trans hnlt hhd32
    have hus32 : x.a.us < 2 ^ 32 := Nat.lt_trans huslt hhd32
    have hname : IsNameN x.σ.store x.a.n := isNameN_of_const hwf hhdv
    refine wpS_callIE T (F := ?Fc) (by xtgt) hct
      ⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl, ⟨x.a.n, L.img x.x.env⟩⟩
      ?hmem ?h14c ?h15c ?hregsc ?hxargs ?hrepc ?htopc ?hloc ?hneedc ?hroomc ?haccc ?hraccc ?hxaccc
      ?hareac ?halc ?hdfc ?hret ?hend
    case hmem =>
      dsimp only
      simp only [IAt, ctnSig, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell, ← h14, ← h15,
        emp_sepConj]
      xnormt
      xent
    case h14c => exact h14
    case h15c => exact h15
    case hregsc => exact ⟨hrdi, hname⟩
    case hxargs => rfl
    case hrepc => exact hrep
    case htopc => exact hφt
    case hloc => exact hlim
    case hneedc =>
      show x.lo.toNat + ndc + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat
      rw [h104]; lia
    case hroomc => exact hroom
    case haccc => exact hka
    case hraccc => exact hra
    case hxaccc => trivial
    case hareac =>
      show StackArea x.lo (s.regs.rsp.toBitVec - 104#64 - 8#64)
      have e : s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 112 := by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e]
      exact harea.below (by lia)
    case halc =>
      show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0
      rw [h104]; lia
    case hdfc => exact hdf
    case hret =>
      intro s1 v σ' x' φ' rt' hcont hres hrep' hgeom hacc' hext hφle hext_pk hrtle hroom' hxpost
      rcases v with _ | ⟨nPc, cs⟩
      · simp only [ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.res, afterCall, MachineData.noMem] at hres
        simp only [IAt, ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.out, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        xstep 2
        ·
          xend
          exact Or.inr ⟨⟨GiveUp.reject, h140, h150, rfl, hkept⟩, end_any hm (by xent)⟩
        · exfalso
          rename_i hz
          rw [hres] at hz
          exact absurd hz (by decide)
      · simp only [ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.res, afterCall, MachineData.noMem] at hres
        obtain ⟨hraxv, hnPc32, hcs32, -⟩ := hres
        simp only [IAt, ctnSig, ConLecheX86.F2.Prove.F11.Nest.NC.out, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        xstep 2
        ·
          exfalso
          rename_i hz
          rw [hz] at hraxv
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        ·
          xrun hk
          ·
            xend
            exact Or.inr ⟨⟨GiveUp.reject, h140, h150, rfl, hkept⟩, end_any hm (by xent)⟩
          ·
            have hlen : nPc ≤ x.a.args.length := by
              have hu : (BitVec.ofNat 64 x.a.args.length).ult s1.regs.rax.toBitVec = false := by
                assumption
              simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hu
              lia
            xcut (.idx ⟨nPc, cs, σ', x', φ', rt', x.a.A⟩ nPc)
            case pre =>
              refine ⟨⟨by rw [hsp'], by rw [hsp'], hdiC, h140, h150, rfl, hkept⟩, hraxv,
                ⟨hcont, hlen, hnPc32, hrep', hgeom, hacc', hext, hφle, hext_pk, hrtle, hroom',
                  fun a ha => LiveE.ext hext (hlive a ha), ⟨hAlen, hAlt, hArdD, hArdA⟩, hn32, hus32,
                  hxpost, rfl⟩,
                ⟨Nat.le_refl _, hlen, ?_⟩,
                ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, hnr, hrep, hφt, hlim,
                  by rw [← hsp']; exact hneed', hroom, hka, hra, hnsacc, by rw [← hsp']; exact harea,
                  by rw [← hsp']; exact hal, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hW⟩⟩
              simp only [Nat.sub_self, List.take_zero]
              rfl
            case mem =>
              refine SepProp.Satisfies.mono (Entails.trans (bodyMemOpen_fold T (nd := nd)
                  (x := x) (t := t) (ra := ra) (R := R) (g := ⟨nPc, cs, σ', x', φ', rt', x.a.A⟩)
                  (extra := CtsOut (LpsEnv (L.img x.x.env)) x.rt rt' s1.regs.rdx.toBitVec cs)
                  (cw := cw) (pw := pw) ?hc ?hp)
                (bodyMem_extra_mono T (E1 := CtsOut (LpsEnv (L.img x.x.env)) x.rt rt'
                  s1.regs.rdx.toBitVec cs) (E2 := Spent T x x.rt rt') cts_region)) ?sat
              case hc =>
                exact ex_pure_intro (Q := fun y => NctxOpen T x y) cw
                  ⟨hcwlen, hcwn, hcwnP, hcwp, hcwni, hcwfo, hcwho, hcwlps,
                    hcwso, hcwlv, hcwbd, hcwpg, hcwrd⟩
              case hp =>
                exact ex_pure_intro (Q := fun y => ProgOpen T x y) pw ⟨hpwv, hpwrd⟩
              case sat =>
                simp only [BodyMemOpen, LentOpen, NctxOpen, ProgOpen, ArgsOpen, Slots, Saved, hpOf,
                  NestCtx.hiAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell,
                  X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil,
                  memRegion_zero, emp_sepConj, sepConj_emp]
                rw [ofNat64_toNat hsiF, ofNat64_toNat hcxK, ofNat64_toNat hr8H,
                  ofNat64_toNat hraxv, hp_slot hcwn hcwnP hpwv hhp64.1,
                  ← hdiC, ← hdxP, ← hr9D, ← h130, ← h120, ← hbp0, ← hbx0, ← hsp']
                xnormt
                xsep hm
            all_goals lia
    case hend =>
      intro ra' a' s1 hg hm'
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg ?_ ?_ hkept, end_any hm' (by xent)⟩))
      · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h140
      · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h150

end ConLecheX86.F2.Prove.F11.Nest.Cont
