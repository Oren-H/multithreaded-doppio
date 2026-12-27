import ConLecheX86.Isa.LinkV2
import ConLecheX86.Compose.HostOf
import DoppioParAsm.Kind

/-!
# More code beside a proved text

The release proves its contracts on hosts in which the instructions of its own text, and no others, may be executed
(`HostOf code ro`). Here: **a contract stays met when more code may be executed** (`meets_moreCode`). The run is the same;
only the permission is wider, and the bytes that may be read and written are the same, so the contract is the same one.

What this is for: a program whose text is the release's text, unchanged, with further routines behind it
(`HostWith code extra ro`). In its host every part of both texts is placed (`HostWith.placed`), and what the release
proves of a call at its own text holds there too (`HostWith.meets`).
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)

namespace Doppio.Par

/-- The host `h` in which more spans may be executed. -/
@[reducible] def moreCode (h : XHost) (E : Std.Rco Int64 → Prop) : XHost := { h with ex := fun r => h.ex r ∨ E r }

theorem allC_moreCode (h : XHost) (E : Std.Rco Int64 → Prop) {post : MachineState → Prop} :
    ∀ e : Effects, @Kraken.Effects.AllC h post e → @Kraken.Effects.AllC (moreCode h E) post e
  | .done _, H => H
  | .unimplemented _, H => H.elim
  | .gp_unaligned .., H => H.elim
  | .divide_error, H => H.elim
  | .unaligned_sp .., H => H.elim
  | .nonmem_load .., H => H.elim
  | .nonmem_store .., H => H.elim
  | .nonmem_rmw .., H => H.elim
  | @Kraken.Effects.undefined _ _ _ cont, H => fun v => allC_moreCode h E (cont v) (H v)
  | .require_read_access _ cont, H => ⟨H.1, allC_moreCode h E (cont ()) H.2⟩
  | .require_write_access _ cont, H => ⟨H.1, allC_moreCode h E (cont ()) H.2⟩
  | .require_exec_access _ cont, H => ⟨.inl H.1, allC_moreCode h E (cont ()) H.2⟩

theorem step1C_moreCode (h : XHost) (E : Std.Rco Int64 → Prop) {e : Executable} {s : MachineState}
    {post : MachineState → Prop} (H : @step1C h e s post) : @step1C (moreCode h E) e s post :=
  ⟨H.1.imp fun _ hb => .inl hb, allC_moreCode h E _ H.2⟩

theorem eventually_moreCode (h : XHost) (E : Std.Rco Int64 → Prop) {e : Executable} {s : MachineState}
    {post : MachineState → Prop} (H : Eventually (@step1C h e) post s) : Eventually (@step1C (moreCode h E) e) post s := by
  induction H with
  | done s hs => exact .done s hs
  | step s m hs _ ih => exact .step s m (step1C_moreCode h E hs) ih

/-- **A contract stays met when more code may be executed.** -/
theorem meets_moreCode (h : XHost) (E : Std.Rco Int64 → Prop) {α : Type} {c : Contract α} {d : Nat} {entry : Int64}
    (H : @Contract.Meets α h c d entry) : @Contract.Meets α (moreCode h E) c d entry :=
  fun x R ra t hc ha hacc hs => eventually_moreCode h E (H x R ra t hc ha hacc hs)

/-- A text that may be executed in `h` may be executed in the wider host. -/
theorem xinfix_moreCode (h : XHost) (E : Std.Rco Int64 → Prop) {p : Program} {k : Nat} (H : @XInfixAt h p k) :
    @XInfixAt (moreCode h E) p k :=
  ⟨H.1, fun j i hj => .inl (H.2 j i hj)⟩

/-! ## The contracts are the same ones

A contract may speak of the bytes that may be read and written. More code does not change these, so at one interface the
contract in the wider host is the contract in the release's host, by definition. -/

section
open ConLecheX86.Prove.F9.Decl ConLecheX86.Prove.F9.ArmX ConLecheX86.F2.Prove.F9.FlushR

variable (h : XHost) (E : Std.Rco Int64 → Prop) (I : Iface)

theorem kindXC_more (tag : Option Nat) : @kindXC (moreCode h E) I tag = @kindXC h I tag := rfl
theorem gateXC_more : @gateXC (moreCode h E) I = @gateXC h I := rfl
theorem stepXC_more : @stepXC (moreCode h E) I = @stepXC h I := rfl
theorem basisC_more : @basisC I (moreCode h E) = @basisC I h := rfl
theorem factsC_more : @factsC I (moreCode h E) = @factsC I h := rfl
theorem flushCR_more (L : ConLecheX86.Prove.F9.Flush.FlushI I) :
    @flushCR I (moreCode h E) L = @flushCR I h L := rfl

/-- The arms by kind, in the wider host. -/
theorem armsX_more {d : Nat} (H : @Kind.ArmsX h I d) : @Kind.ArmsX (moreCode h E) I d :=
  @Kind.ArmsX.mk (moreCode h E) I d (meets_moreCode h E H.thm) (meets_moreCode h E H.defn) (meets_moreCode h E H.ind)
    (meets_moreCode h E H.ax) (meets_moreCode h E H.opq) (meets_moreCode h E H.quot)

end

/-! ## The host of a call of the longer text -/

/-- **The host of a checked call of the text `code ++ extra`**: a host of the release's text `code` (`HostOf`), in which
the instructions of `extra` may be executed too. -/
class HostWith (code extra ro : Program) [H : XHost] : Prop where
  out : ∃ (h : XHost) (E : Std.Rco Int64 → Prop), @HostOf code ro h ∧ H = moreCode h E ∧ ∃ k, @XInfixAt H extra k

/-- Where `code ++ extra` is placed, there is one. -/
theorem hostWith_call {code extra ro : Program} [Host] {k0 k1 : Nat} (a : CallArgs) (t : MachineData)
    (hc : Code (code ++ extra) k0) (hr : Code ro k1) :
    @HostWith code extra ro (moreCode (ConLecheX86.Engine.xhostOf code ro k0 k1 a t)
      (ConLecheX86.Check.V2.ExecIn extra (k0 + code.length))) := by
  obtain ⟨h1, h2⟩ := List.IsInfixAt.append hc
  have hx := ConLecheX86.Engine.xinfix_of_code (code := extra) (ro := ro) (k1 := k1) (a := a) (t := t) h2
  exact @HostWith.mk code extra ro (_) ⟨_, _, ConLecheX86.Compose.hostOf_call k0 k1 a t h1 hr, rfl, _, h2,
    fun j i hj => .inr (hx.2 j i hj)⟩

/-- A part of the new code is placed. -/
theorem HostWith.placed {code extra ro f : Program} [XHost] [hh : HostWith code extra ro] (hf : f <:+: extra) :
    ∃ k, XInfixAt f k := by
  obtain ⟨-, -, -, -, k, hk⟩ := hh.out
  obtain ⟨s, u, rfl⟩ := hf
  exact ⟨_, (XInfixAt.append_left hk).append_right⟩

/-- **What the release proves of a call at its own text holds beside the new code**: whatever contract the release proves
in every host of `code` holds in the host of `code ++ extra`, with the release's own host `h` for what the contract says of
memory. -/
theorem HostWith.meets {code extra ro : Program} [H : XHost] [hh : HostWith code extra ro] :
    ∃ h : XHost, @HostOf code ro h ∧ H.toHost = h.toHost ∧ H.rd = h.rd ∧ H.wr = h.wr ∧
      ∀ {α : Type} {c : Contract α} {d : Nat} {entry : Int64}, @Contract.Meets α h c d entry →
        @Contract.Meets α H c d entry := by
  obtain ⟨h, E, ho, rfl, -⟩ := hh.out
  exact ⟨h, ho, rfl, rfl, rfl, fun hc => meets_moreCode h E hc⟩

end Doppio.Par

#print axioms Doppio.Par.meets_moreCode
#print axioms Doppio.Par.hostWith_call
#print axioms Doppio.Par.HostWith.meets
