import ConLecheX86.F2.Prove.F7.Infer.AppFree
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.Hand.Prove.F5.InlineLoops
import ConLecheX86.Hand.Prove.F5.HeadWalk
import ConLecheX86.Hand.Prove.F5.SpWalkR
import ConLecheX86.F2.Prove.F7.Infer.Frame
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body.App
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-- The arguments `spine_fill` writes are live: `appArgsAccS` answers the handles of the decode's arguments. -/
theorem args_live {st : Store} (hwf : st.WF) {e : Handle} {args : List Handle} (hl : LiveE st e)
    (ha : Red.appArgsAccS st e [] = some args) : ∀ a ∈ args, LiveE st a := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (dec_of_live hwf hl)
  obtain ⟨hs, hhs, hd⟩ := ConLecheX86.Link.appArgsAccS_decode hE ha
  rw [List.append_nil] at hhs
  subst hhs
  intro a hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
  obtain ⟨hlen, hel⟩ := ConLecheX86.Link.decEs_getElem hd
  exact live_of_decode (hel i hi (hlen ▸ hi))

/-- The knot's words with the limit cell in the open (the room check reads it). -/
theorem knotWords_eq (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    KnotWords S lim φ e = ((S + 56#64) ↦₆₄ lim) ∗ (ConLecheX86.Prove.F7.FuelCell S φ ∗ TowerCell S e) := rfl

set_option maxRecDepth 4000 in
/-- Where the block `b27s` sits in the code. -/
theorem hb_b27s [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27s (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (hk)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t3` sits in the code. -/
theorem hb_b27t3 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t3 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (hk))))))))))))))))))))))))))))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t2` sits in the code. -/
theorem hb_b27t2 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t2 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (hk)))))))))))))))))))))))))))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t1` sits in the code. -/
theorem hb_b27t1 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t1 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (hk))))))))))))))))))))))))))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27k` sits in the code. -/
theorem hb_b27k [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27k (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + InferBody.b27t1.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (hk)))))))))))))))))))))))))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `infer_body__spd` ends. -/
theorem he_b27k (k : Nat) :
    k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + (ConLecheX86.Hand.Prove.F5.SpWalkR.sp1Blk "infer_body__sp1").length + InferBody.b27k.length =
      k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b3a.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.n_lets_ty_put.length + InferBody.n_lets_val_put.length + InferBody.b10f.length + InferBody.n_lets_end_put.length + InferBody.b11.length + InferBody.b12.length + InferBody.b12f.length + InferBody.b12n.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + InferBody.b27t1.length + InferBody.b27k.length := rfl

theorem shr2_eq {a : Nat} (h : 4 * a < 2 ^ 64) : BitVec.ofNat 64 (4 * a) >>> 2 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The arm's buffer carved** (the walk's layout): the stack area below the arguments' first cell `bp` is the area below `sp`, the six frame words at
`sp .. sp + 40` and the `nd - 48 - 4 k` bytes at `sp + 48`, which end at `bp`. -/
theorem buf_split6 {lo sp bp : BitVec 64} {nd k : Nat} (hlo : lo.toNat ≤ sp.toNat) (hbp : sp.toNat + nd = bp.toNat + 4 * k) (hk : 4 * k + 48 ≤ nd) :
    memRegion lo (bp.toNat - lo.toNat) =
      memRegion lo (sp.toNat - lo.toNat) ∗ (memRegion sp 8 ∗ memRegion (sp + 8#64) 8 ∗ memRegion (sp + 16#64) 8 ∗ memRegion (sp + 24#64) 8 ∗
        memRegion (sp + 32#64) 8 ∗ memRegion (sp + 40#64) 8 ∗ memRegion (sp + 48#64) (nd - 48 - 4 * k)) := by
  have hqL := bp.isLt
  have h0 : lo + BitVec.ofNat 64 (sp.toNat - lo.toNat) = sp := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  obtain ⟨r, hr⟩ : ∃ r, r = nd - 48 - 4 * k := ⟨_, rfl⟩
  have h8 : ∀ (a : BitVec 64) (j : Nat), j ≤ 40 → memRegion a (8 + (j + r)) = memRegion a 8 ∗ memRegion (a + 8#64) (j + r) := fun a j hj =>
    memRegion_split a 8 (j + r) (by omega)
  rw [show bp.toNat - lo.toNat = (sp.toNat - lo.toNat) + (8 + (40 + r)) by omega, memRegion_split lo _ _ (by omega), h0, h8 sp 40 (by omega),
    show 40 + r = 8 + (32 + r) by omega, h8 _ 32 (by omega), show 32 + r = 8 + (24 + r) by omega, h8 _ 24 (by omega),
    show 24 + r = 8 + (16 + r) by omega, h8 _ 16 (by omega), show 16 + r = 8 + (8 + r) by omega, h8 _ 8 (by omega),
    show 8 + r = 8 + (0 + r) by omega, h8 _ 0 (by omega), show 0 + r = nd - 48 - 4 * k by omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

end ConLecheX86.F2.Prove.F7.Infer.Body.App
