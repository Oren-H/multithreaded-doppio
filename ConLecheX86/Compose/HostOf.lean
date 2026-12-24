import ConLecheX86.Isa.LinkV2
import ConLecheX86.Isa.OutKeep

open Kraken.X64

namespace ConLecheX86.Compose

open X86WP ConLecheX86.Check

/-- **The host of a checked call of the placed text `code ro`**, all of the call's writable bytes or a part of them. -/
class HostOf (code ro : Program) [H : XHost] : Prop where
  out : ∃ (h : Host) (k0 k1 : Nat) (a : CallArgs) (t : MachineData), @Code h code k0 ∧ @Code h ro k1 ∧
    ∃ Q : Nat → Prop, H = (@ConLecheX86.Engine.xhostOf h code ro k0 k1 a t).narrow Q

/-- Two hosts that differ in the writable bytes alone. -/
theorem xhost_wr (h : XHost) {w w' : Nat → Prop} (e : w = w') (p : ∀ x, w x → h.rd x) (p' : ∀ x, w' x → h.rd x) :
    ({ h with wr := w, wr_rd := p } : XHost) = { h with wr := w', wr_rd := p' } := by subst e; rfl

/-- Nothing taken away. -/
theorem narrow_all (h : XHost) : h.narrow (fun _ => True) = h := xhost_wr h (funext fun _ => propext (and_iff_left trivial)) _ h.wr_rd

/-- Taken away twice. -/
theorem narrow_narrow (h : XHost) (Q Q' : Nat → Prop) : (h.narrow Q).narrow Q' = h.narrow (fun x => Q x ∧ Q' x) :=
  xhost_wr h (funext fun _ => propext and_assoc) _ _

/-- **The host of a checked call is one**. -/
theorem hostOf_call {code ro : Program} [Host] (k0 k1 : Nat) (a : CallArgs) (t : MachineData)
    (hc : Code code k0) (hr : Code ro k1) : @HostOf code ro (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) :=
  @HostOf.mk code ro (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) ⟨_, k0, k1, a, t, hc, hr, _, (narrow_all _).symm⟩

/-- **With fewer writable bytes it is one still**. -/
theorem hostOf_narrow {code ro : Program} [H : XHost] [hh : HostOf code ro] (Q : Nat → Prop) : @HostOf code ro (H.narrow Q) := by
  obtain ⟨h, k0, k1, a, t, hc, hr, Q0, e⟩ := hh.out
  exact @HostOf.mk code ro (H.narrow Q) ⟨h, k0, k1, a, t, hc, hr, _, by rw [e]; exact narrow_narrow _ _ _⟩

/-- A part of the placed text is placed, in every checked call's host. -/
theorem xinfix_of_infix [Host] {code ro f : Program} (h : f <:+: code) {k0 k1 : Nat} {a : CallArgs}
    {t : MachineData} (hc : Code code k0) : ∃ k, @XInfixAt (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) f k := by
  obtain ⟨s, u, rfl⟩ := h
  letI := ConLecheX86.Engine.xhostOf (s ++ f ++ u) ro k0 k1 a t
  exact ⟨k0 + s.length,
    (XInfixAt.append_left (ConLecheX86.Engine.xinfix_of_code (ro := ro) (k1 := k1) (a := a) (t := t) hc)).append_right⟩

/-- **In the host of a checked call of `code ro`, every part of `code` is placed**. -/
theorem HostOf.placed {code ro f : Program} [XHost] [hh : HostOf code ro] (h : f <:+: code) :
    ∃ k, XInfixAt f k := by
  obtain ⟨_, k0, k1, a, t, hc, -, Q, e⟩ := hh.out
  subst e
  obtain ⟨k, hk⟩ := xinfix_of_infix (ro := ro) (k1 := k1) (a := a) (t := t) h hc
  exact ⟨k, hk⟩

theorem inf_l {f a b : Program} (h : f <:+: a) : f <:+: a.append b := h.trans (List.prefix_append a b).isInfix
theorem inf_r {f a b : Program} (h : f <:+: b) : f <:+: a.append b := h.trans (List.suffix_append a b).isInfix

/-- `f <:+: t` for a text `t` written as an append tree with `f` among its leaves (use after `delta <the text>`). -/
syntax "infix_tree" : tactic
macro_rules
  | `(tactic| infix_tree) => `(tactic| first
      | with_reducible exact List.infix_refl _
      | (with_reducible apply inf_l); infix_tree
      | (with_reducible apply inf_r); infix_tree)

end ConLecheX86.Compose
