import ConLecheX86.F2.Prove.Env.TestForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.Tests

variable [XHost]

/-- **The area of a found record.** -/
theorem crecAt_area {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx S : BitVec 64}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (a : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      EnvCells S e = ((a ↦₆₄* ws) ∗ Rest) ∧ rdx = a ∧ rax = a + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
        lim ≤ ws.length ∧ 0 < a.toNat ∧ a.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ ws.length < 2 ^ 32 ∧
        WrOK a (8 * ws.length) := by
  obtain ⟨o, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), ?_, h2, h1, h3, hr.et_le, hr.eb_geom.1,
      hr.eb_geom.2, hr.ews_cap, ha.1⟩
    unfold EnvCells; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), ?_, h2, h1, h3, hr.rt_le, hr.rb_geom.1,
      Nat.le_of_lt hr.rb_geom.2, ?_, ha.2.2.2⟩
    · unfold EnvCells; ac_rfl
    · rw [hr.rws_len]; decide

end ConLecheX86.F2.Prove.Env.Tests
