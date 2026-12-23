import ConLecheX86.F2.Prove.F7.DefeqStuckCuts
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.DefeqStuck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.DefeqStuck

/-! ## The tag byte of a live expression node -/

theorem tag_lt (v : NodeE) : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]

/-- The low byte of a live expression node's header word, zero-extended to 32 bits, is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := tag_lt e
  have ht' : (BitVec.setWidth 8 (us.getD h 0#32)).toNat = tagOf (.e e) := by
    rw [ConLecheX86.F2.Prove.F5.Spine.tag_byte]; exact ht
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht' ⊢
  omega

/-- `tag_val` at a register-side index `r` equal to the handle (the form the stepper leaves for
`movzbl 0(%r15,%rbx,4)`: the unit index is the zero-extended register, not the handle). -/
theorem tag_val_at {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {r : Nat} (hr : r = h) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD r 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  subst hr; exact tag_val har hv

/-- `cmpl $c, %eax` equal: the tag is `c`. -/
theorem tag_eq_of {v : NodeE} {c : Nat} (hc : c < 256)
    (h : BitVec.ofNat 32 (tagOf (.e v)) = BitVec.ofNat 32 c) : tagOf (.e v) = c := by
  have h1 := tag_lt v
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- `cmpl $c, %eax` not equal: the tag is not `c`. -/
theorem tag_ne_of {v : NodeE} {c : Nat} (_hc : c < 256)
    (h : (BitVec.ofNat 32 (tagOf (.e v)) == BitVec.ofNat 32 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  rw [he, beq_self_eq_true] at h
  exact Bool.noConfusion h

/-- `movzbl` of a tag byte, as the register holds it after the rewriting of the two loads: `%eax` holds
`tagOf (.e va)` and `%ecx` holds `tagOf (.e vb)` at every jump of the dispatch (`.fvar` and
`.const` ask for the `%ecx` one: their own block starts with a `cmpl` on `%ecx`). -/
theorem zx_tag (v : NodeE) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 (tagOf (.e v)))).toNat = tagOf (.e v) := by
  have := tag_lt v
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## One small fact of the heap layer the prologue needs -/

/-- An existential assertion holds of a memory exactly when one of its instances does (the scratch slot: any
8 bytes are a word, `memRegion_eight`). -/
theorem satisfies_sepExists {α : Type} {P : α → SepProp} {m : Mem 64} :
    (m ⊨ ∃∗ v, P v) ↔ ∃ v, m ⊨ P v := by
  constructor
  · rintro ⟨h, ⟨v, hv⟩, hk⟩; exact ⟨v, h, hv, hk⟩
  · rintro ⟨v, h, hv, hk⟩; exact ⟨h, ⟨v, hv⟩, hk⟩

/-! ## The model at the two `jmp defeq_stuck__irrel` edges -/

/-- **The model's `jmp __irrel` fall-outs.** On a pair of views whose tags match no arm of
`M3c.defeqStuckH` but its last, `defeqStuckH` IS `stuckIrrelH`. The five hypotheses are what the two
`jmp defeq_stuck__irrel` edges give: from the entry `ta ∉ {6,5,2,4}` and `tb ≠ 6`; from `defeq_stuck__app_a`
`ta = 5` and `tb ∉ {5,6}`. -/
theorem m_irrel {e : Bool} {k : KnotH} {fe : EnvV} {d a b : Handle} {σ : RState} {va vb : NodeE}
    (hva : σ.store.viewE? a = some va) (hvb : σ.store.viewE? b = some vb)
    (h6a : tagOf (.e va) ≠ 6) (h6b : tagOf (.e vb) ≠ 6)
    (haa : ¬(tagOf (.e va) = 5 ∧ tagOf (.e vb) = 5))
    (hff : ¬(tagOf (.e va) = 2 ∧ tagOf (.e vb) = 2))
    (hcc : ¬(tagOf (.e va) = 4 ∧ tagOf (.e vb) = 4)) :
    M3c.defeqStuckHF2 e k fe d a b σ = M3c.stuckIrrelHF2 e k fe d a b σ := by
  rw [M3c.defeqStuckHF2]
  cases va <;> cases vb <;>
    first
      | exact absurd rfl h6a
      | exact absurd rfl h6b
      | exact absurd ⟨rfl, rfl⟩ haa
      | exact absurd ⟨rfl, rfl⟩ hff
      | exact absurd ⟨rfl, rfl⟩ hcc
      | rm_simp [viewE, hva, hvb]

/-! ## The region -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
/-- **The entry region of `defeq_stuck`**: the stack guard, the prologue and the tag dispatch, leaving at the
arm cut each `je` selects and at `.irrel` for the two `jmp defeq_stuck__irrel` edges. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.DefeqStuck.code k) (n : Nat)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((armC V K M3c.defeqStuckHF2 n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hargT⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlim, -⟩ := hargs
  obtain ⟨hkacc, -, harea⟩ := hacc
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hkacc.1.1
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hslack : cStackSlack = 1048576 := rfl
    have hrspLt := s.regs.rsp.toBitVec.isLt
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
    have hBw : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hkacc.1.2.1
    have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hBw
    obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
    obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
    obtain ⟨-, -, -, haLen, -⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hva
    obtain ⟨-, -, -, hbLen, -⟩ := F2.Prove.F5.Spine.live_facts hrep.1 hvb
    have hbxA : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := zx32 hdi ha32
    have hbpB : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := zx32 hsi hb32
    have haLt : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat
        < x.x.img.us.length := by omega
    have hbLt : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat
        < x.x.img.us.length := by omega
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hal40 : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by omega
    have hsp40 : s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]
    have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
    have haccT : (armC V K M3c.defeqStuckHF2 n).acc x t :=
      ⟨hkacc, trivial, by rw [← hsp]; exact harea⟩
    have hstate : DsState V K n x t x.σ x.x x.φ :=
      ⟨hargT, haccT, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl x.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, by omega⟩
    rw [memRegion_split_below (n := 40) h40]
    simp only [KCells, StoreCells2]
    rw [← h15]
    xrun hk
    all_goals
      simp only [tag_val_at hrep.1.arena hva hbxA, tag_val_at hrep.1.arena hvb hbpB] at *
    ·
      have ea6 : BitVec.ofNat 32 (tagOf (.e va)) = 6#32 := by assumption
      xcut (Cut.lamA va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩,tag_eq_of (c := 6) (by omega) ea6⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have nea6 : (BitVec.ofNat 32 (tagOf (.e va)) == 6#32) = false := by assumption
      have eb6 : BitVec.ofNat 32 (tagOf (.e vb)) = 6#32 := by assumption
      xcut (Cut.lamB va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩,tag_ne_of (c := 6) (by omega) nea6, tag_eq_of (c := 6) (by omega) eb6⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have neb6 : (BitVec.ofNat 32 (tagOf (.e vb)) == 6#32) = false := by assumption
      have ea2 : BitVec.ofNat 32 (tagOf (.e va)) = 2#32 := by assumption
      xcut (Cut.fvar va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩, tag_eq_of (c := 2) (by omega) ea2, tag_ne_of (c := 6) (by omega) neb6,
          zx_tag vb⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have neb6 : (BitVec.ofNat 32 (tagOf (.e vb)) == 6#32) = false := by assumption
      have ea4 : BitVec.ofNat 32 (tagOf (.e va)) = 4#32 := by assumption
      xcut (Cut.const va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩, tag_eq_of (c := 4) (by omega) ea4, tag_ne_of (c := 6) (by omega) neb6,
          zx_tag vb⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have nea6 : (BitVec.ofNat 32 (tagOf (.e va)) == 6#32) = false := by assumption
      have neb6 : (BitVec.ofNat 32 (tagOf (.e vb)) == 6#32) = false := by assumption
      have nea5 : (BitVec.ofNat 32 (tagOf (.e va)) == 5#32) = false := by assumption
      have nea2 : (BitVec.ofNat 32 (tagOf (.e va)) == 2#32) = false := by assumption
      have nea4 : (BitVec.ofNat 32 (tagOf (.e va)) == 4#32) = false := by assumption
      have t6a := tag_ne_of (c := 6) (by omega) nea6
      have t6b := tag_ne_of (c := 6) (by omega) neb6
      have t5a := tag_ne_of (c := 5) (by omega) nea5
      have t2a := tag_ne_of (c := 2) (by omega) nea2
      have t4a := tag_ne_of (c := 4) (by omega) nea4
      xcut (Cut.irrel x.σ x.x x.φ)
      · exact ⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, fun v σ' h => (m_irrel hva hvb t6a t6b (by rintro ⟨p, q⟩; omega)
            (by rintro ⟨p, q⟩; omega) (by rintro ⟨p, q⟩; omega)).trans h⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (10 : Nat) < 30)
    ·
      have ea5 : BitVec.ofNat 32 (tagOf (.e va)) = 5#32 := by assumption
      have eb5 : BitVec.ofNat 32 (tagOf (.e vb)) = 5#32 := by assumption
      xcut (Cut.appApp va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩,tag_eq_of (c := 5) (by omega) ea5, tag_eq_of (c := 5) (by omega) eb5, hdi, hsi, hdx⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have ea5 : BitVec.ofNat 32 (tagOf (.e va)) = 5#32 := by assumption
      have t5a := tag_eq_of (c := 5) (by omega) ea5
      have eb6 : BitVec.ofNat 32 (tagOf (.e vb)) = 6#32 := by assumption
      xcut (Cut.lamB va vb)
      · exact ⟨⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, hva, hvb⟩,by omega, tag_eq_of (c := 6) (by omega) eb6⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (20 : Nat) < 30)
    ·
      have neb6 : (BitVec.ofNat 32 (tagOf (.e vb)) == 6#32) = false := by assumption
      have ea5 : BitVec.ofNat 32 (tagOf (.e va)) = 5#32 := by assumption
      have neb5 : (BitVec.ofNat 32 (tagOf (.e vb)) == 5#32) = false := by assumption
      have t6b := tag_ne_of (c := 6) (by omega) neb6
      have t5a := tag_eq_of (c := 5) (by omega) ea5
      have t6a : tagOf (.e va) ≠ 6 := by omega
      have t5b := tag_ne_of (c := 5) (by omega) neb5
      xcut (Cut.irrel x.σ x.x x.φ)
      · exact ⟨⟨hsp40, hbxA, hbpB, hdx, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept, hal40⟩,
          hstate, fun v σ' h => (m_irrel hva hvb t6a t6b (by rintro ⟨p, q⟩; omega)
            (by rintro ⟨p, q⟩; omega) (by rintro ⟨p, q⟩; omega)).trans h⟩
      · simp only [DsMem, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        rw [hr40, ← h14, ← h15, ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xnormt
        simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right] at hm
        obtain ⟨w0, hm⟩ := satisfies_sepExists.mp hm
        exact ⟨w0, by xsep hm⟩
      · exact (by decide : (10 : Nat) < 30)

end ConLecheX86.F2.Prove.F7.DefeqStuck
