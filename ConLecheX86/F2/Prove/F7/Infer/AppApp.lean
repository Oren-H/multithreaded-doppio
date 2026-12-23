import ConLecheX86.F2.Prove.F7.Infer.AppSend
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

/-- Opening the argument buffer: its `4 k` bytes are `k` u32 cells of some values. -/
theorem wpS_open_words [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {a : BitVec 64} {k : Nat} (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 a old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a (4 * k) ∗ F)) := by
  intro m hm
  have hm1 : m ⊨ emp ∗ ((∃∗ vs : List (BitVec 32), ⌜vs.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a vs) ∗ F) := by
    rw [emp_sepConj]
    exact SepProp.Satisfies.mono (sepConj_mono_left (region_words32 k a hk)) hm
  obtain ⟨old, hl, hm2⟩ := sat_open1 hm1
  rw [emp_sepConj] at hm2
  exact h old hl m hm2

set_option maxRecDepth 4000 in
/-- Where the block `b27s` sits in the code. -/
theorem hb_b27s [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27s (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (InferBody.b0 ++ InferBody.b1 ++ InferBody.b2 ++ InferBody.b3 ++ InferBody.b4 ++ InferBody.b5 ++ InferBody.b6 ++ InferBody.b7 ++ InferBody.b8 ++ InferBody.b9 ++ InferBody.b10 ++ InferBody.b10n ++ InferBody.b10c ++ InferBody.b10d ++ InferBody.b10l ++ InferBody.b10f ++ InferBody.b11 ++ InferBody.b12 ++ InferBody.b13 ++ InferBody.b14 ++ InferBody.b15 ++ InferBody.b16 ++ InferBody.b17 ++ InferBody.b18 ++ InferBody.b19 ++ InferBody.b19c ++ InferBody.b20 ++ InferBody.b21 ++ InferBody.b22 ++ InferBody.b22w ++ InferBody.b22l ++ InferBody.b22s ++ InferBody.b22y ++ InferBody.b22b ++ InferBody.b23 ++ InferBody.b24 ++ InferBody.b25 ++ InferBody.b26 ++ InferBody.b27 ++ InferBody.b27s ++ InferBody.b27t3 ++ InferBody.b27t2 ++ InferBody.b27t1 ++ InferBody.b27k ++ InferBody.b28 ++ InferBody.b28s ++ InferBody.b28p ++ InferBody.b28g ++ InferBody.b28a ++ InferBody.b28b ++ InferBody.b28c ++ InferBody.b28m ++ InferBody.b28d ++ InferBody.b32 ++ InferBody.b32n ++ InferBody.b32w ++ InferBody.b32m ++ InferBody.b32c ++ InferBody.b32l ++ InferBody.b32o ++ InferBody.b32s ++ InferBody.b29 ++ InferBody.b30 ++ InferBody.b31 ++ InferBody.b33 ++ InferBody.b34 ++ InferBody.b35) k from hk))))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t3` sits in the code. -/
theorem hb_b27t3 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t3 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (InferBody.b0 ++ InferBody.b1 ++ InferBody.b2 ++ InferBody.b3 ++ InferBody.b4 ++ InferBody.b5 ++ InferBody.b6 ++ InferBody.b7 ++ InferBody.b8 ++ InferBody.b9 ++ InferBody.b10 ++ InferBody.b10n ++ InferBody.b10c ++ InferBody.b10d ++ InferBody.b10l ++ InferBody.b10f ++ InferBody.b11 ++ InferBody.b12 ++ InferBody.b13 ++ InferBody.b14 ++ InferBody.b15 ++ InferBody.b16 ++ InferBody.b17 ++ InferBody.b18 ++ InferBody.b19 ++ InferBody.b19c ++ InferBody.b20 ++ InferBody.b21 ++ InferBody.b22 ++ InferBody.b22w ++ InferBody.b22l ++ InferBody.b22s ++ InferBody.b22y ++ InferBody.b22b ++ InferBody.b23 ++ InferBody.b24 ++ InferBody.b25 ++ InferBody.b26 ++ InferBody.b27 ++ InferBody.b27s ++ InferBody.b27t3 ++ InferBody.b27t2 ++ InferBody.b27t1 ++ InferBody.b27k ++ InferBody.b28 ++ InferBody.b28s ++ InferBody.b28p ++ InferBody.b28g ++ InferBody.b28a ++ InferBody.b28b ++ InferBody.b28c ++ InferBody.b28m ++ InferBody.b28d ++ InferBody.b32 ++ InferBody.b32n ++ InferBody.b32w ++ InferBody.b32m ++ InferBody.b32c ++ InferBody.b32l ++ InferBody.b32o ++ InferBody.b32s ++ InferBody.b29 ++ InferBody.b30 ++ InferBody.b31 ++ InferBody.b33 ++ InferBody.b34 ++ InferBody.b35) k from hk)))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t2` sits in the code. -/
theorem hb_b27t2 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t2 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (InferBody.b0 ++ InferBody.b1 ++ InferBody.b2 ++ InferBody.b3 ++ InferBody.b4 ++ InferBody.b5 ++ InferBody.b6 ++ InferBody.b7 ++ InferBody.b8 ++ InferBody.b9 ++ InferBody.b10 ++ InferBody.b10n ++ InferBody.b10c ++ InferBody.b10d ++ InferBody.b10l ++ InferBody.b10f ++ InferBody.b11 ++ InferBody.b12 ++ InferBody.b13 ++ InferBody.b14 ++ InferBody.b15 ++ InferBody.b16 ++ InferBody.b17 ++ InferBody.b18 ++ InferBody.b19 ++ InferBody.b19c ++ InferBody.b20 ++ InferBody.b21 ++ InferBody.b22 ++ InferBody.b22w ++ InferBody.b22l ++ InferBody.b22s ++ InferBody.b22y ++ InferBody.b22b ++ InferBody.b23 ++ InferBody.b24 ++ InferBody.b25 ++ InferBody.b26 ++ InferBody.b27 ++ InferBody.b27s ++ InferBody.b27t3 ++ InferBody.b27t2 ++ InferBody.b27t1 ++ InferBody.b27k ++ InferBody.b28 ++ InferBody.b28s ++ InferBody.b28p ++ InferBody.b28g ++ InferBody.b28a ++ InferBody.b28b ++ InferBody.b28c ++ InferBody.b28m ++ InferBody.b28d ++ InferBody.b32 ++ InferBody.b32n ++ InferBody.b32w ++ InferBody.b32m ++ InferBody.b32c ++ InferBody.b32l ++ InferBody.b32o ++ InferBody.b32s ++ InferBody.b29 ++ InferBody.b30 ++ InferBody.b31 ++ InferBody.b33 ++ InferBody.b34 ++ InferBody.b35) k from hk))))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27t1` sits in the code. -/
theorem hb_b27t1 [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27t1 (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (InferBody.b0 ++ InferBody.b1 ++ InferBody.b2 ++ InferBody.b3 ++ InferBody.b4 ++ InferBody.b5 ++ InferBody.b6 ++ InferBody.b7 ++ InferBody.b8 ++ InferBody.b9 ++ InferBody.b10 ++ InferBody.b10n ++ InferBody.b10c ++ InferBody.b10d ++ InferBody.b10l ++ InferBody.b10f ++ InferBody.b11 ++ InferBody.b12 ++ InferBody.b13 ++ InferBody.b14 ++ InferBody.b15 ++ InferBody.b16 ++ InferBody.b17 ++ InferBody.b18 ++ InferBody.b19 ++ InferBody.b19c ++ InferBody.b20 ++ InferBody.b21 ++ InferBody.b22 ++ InferBody.b22w ++ InferBody.b22l ++ InferBody.b22s ++ InferBody.b22y ++ InferBody.b22b ++ InferBody.b23 ++ InferBody.b24 ++ InferBody.b25 ++ InferBody.b26 ++ InferBody.b27 ++ InferBody.b27s ++ InferBody.b27t3 ++ InferBody.b27t2 ++ InferBody.b27t1 ++ InferBody.b27k ++ InferBody.b28 ++ InferBody.b28s ++ InferBody.b28p ++ InferBody.b28g ++ InferBody.b28a ++ InferBody.b28b ++ InferBody.b28c ++ InferBody.b28m ++ InferBody.b28d ++ InferBody.b32 ++ InferBody.b32n ++ InferBody.b32w ++ InferBody.b32m ++ InferBody.b32c ++ InferBody.b32l ++ InferBody.b32o ++ InferBody.b32s ++ InferBody.b29 ++ InferBody.b30 ++ InferBody.b31 ++ InferBody.b33 ++ InferBody.b34 ++ InferBody.b35) k from hk)))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4000 in
/-- Where the block `b27k` sits in the code. -/
theorem hb_b27k [XHost] {k : Nat} (hk : XInfixAt InferBody.code k) :
    XInfixAt InferBody.b27k (k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + InferBody.b27t1.length) := by
  have h := X86WP.infix_append_right (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (X86WP.infix_append_left (show XInfixAt (InferBody.b0 ++ InferBody.b1 ++ InferBody.b2 ++ InferBody.b3 ++ InferBody.b4 ++ InferBody.b5 ++ InferBody.b6 ++ InferBody.b7 ++ InferBody.b8 ++ InferBody.b9 ++ InferBody.b10 ++ InferBody.b10n ++ InferBody.b10c ++ InferBody.b10d ++ InferBody.b10l ++ InferBody.b10f ++ InferBody.b11 ++ InferBody.b12 ++ InferBody.b13 ++ InferBody.b14 ++ InferBody.b15 ++ InferBody.b16 ++ InferBody.b17 ++ InferBody.b18 ++ InferBody.b19 ++ InferBody.b19c ++ InferBody.b20 ++ InferBody.b21 ++ InferBody.b22 ++ InferBody.b22w ++ InferBody.b22l ++ InferBody.b22s ++ InferBody.b22y ++ InferBody.b22b ++ InferBody.b23 ++ InferBody.b24 ++ InferBody.b25 ++ InferBody.b26 ++ InferBody.b27 ++ InferBody.b27s ++ InferBody.b27t3 ++ InferBody.b27t2 ++ InferBody.b27t1 ++ InferBody.b27k ++ InferBody.b28 ++ InferBody.b28s ++ InferBody.b28p ++ InferBody.b28g ++ InferBody.b28a ++ InferBody.b28b ++ InferBody.b28c ++ InferBody.b28m ++ InferBody.b28d ++ InferBody.b32 ++ InferBody.b32n ++ InferBody.b32w ++ InferBody.b32m ++ InferBody.b32c ++ InferBody.b32l ++ InferBody.b32o ++ InferBody.b32s ++ InferBody.b29 ++ InferBody.b30 ++ InferBody.b31 ++ InferBody.b33 ++ InferBody.b34 ++ InferBody.b35) k from hk))))))))))))))))))))))))
  simp only [List.length_append, ← Nat.add_assoc] at h
  exact h

/-- Where the block `infer_body__spd` ends. -/
theorem he_b27k (k : Nat) :
    k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + (ConLecheX86.Hand.Prove.F5.SpWalkR.sp1Blk "infer_body__sp1").length + InferBody.b27k.length =
      k + InferBody.b0.length + InferBody.b1.length + InferBody.b2.length + InferBody.b3.length + InferBody.b4.length + InferBody.b5.length + InferBody.b6.length + InferBody.b7.length + InferBody.b8.length + InferBody.b9.length + InferBody.b10.length + InferBody.b10n.length + InferBody.b10c.length + InferBody.b10d.length + InferBody.b10l.length + InferBody.b10f.length + InferBody.b11.length + InferBody.b12.length + InferBody.b13.length + InferBody.b14.length + InferBody.b15.length + InferBody.b16.length + InferBody.b17.length + InferBody.b18.length + InferBody.b19.length + InferBody.b19c.length + InferBody.b20.length + InferBody.b21.length + InferBody.b22.length + InferBody.b22w.length + InferBody.b22l.length + InferBody.b22s.length + InferBody.b22y.length + InferBody.b22b.length + InferBody.b23.length + InferBody.b24.length + InferBody.b25.length + InferBody.b26.length + InferBody.b27.length + InferBody.b27s.length + InferBody.b27t3.length + InferBody.b27t2.length + InferBody.b27t1.length + InferBody.b27k.length := rfl

/-- `andq $4` on four times a number: four times its parity. -/
theorem land4 (l : Nat) : (4 * l) &&& 4 = 4 * (l % 2) := by
  have h1 : 4 * l = l <<< 2 := by rw [Nat.shiftLeft_eq]; omega
  have h3 : 4 * (l % 2) = (l % 2) <<< 2 := by rw [Nat.shiftLeft_eq]; omega
  rw [h1, h3, show (4 : Nat) = 1 <<< 2 from rfl, ← Nat.shiftLeft_and_distrib, Nat.and_one_is_mod]

theorem and4_eq {l : Nat} (hl : 4 * l < 2 ^ 64) :
    (BitVec.ofNat 64 (4 * l) &&& 4#64) = BitVec.ofNat 64 (4 * (l % 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (4 * l) % 2 ^ 64 &&& 4 % 2 ^ 64 = (4 * (l % 2)) % 2 ^ 64
  have hA : 4 * l % 2 ^ 64 = 4 * l := Nat.mod_eq_of_lt hl
  have hB : 4 * (l % 2) % 2 ^ 64 = 4 * (l % 2) := Nat.mod_eq_of_lt (by omega)
  have h4 : (4 : Nat) % 2 ^ 64 = 4 := Nat.mod_eq_of_lt (by omega)
  rw [hA, hB, h4, land4]

theorem shr2_eq {a : Nat} (h : 4 * a < 2 ^ 64) : BitVec.ofNat 64 (4 * a) >>> 2 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The arm's buffer carved** (the walk's layout): the stack area below `q` is the area below `sp`, the `nd - 48 -
4 (k + o)` bytes at `sp`, the six frame words at `bp - 48 .. bp - 8` and the `4 o` bytes of the pad at `bp`, which
end at `q`. -/
theorem buf_split630 {lo sp bp q : BitVec 64} {nd k o : Nat} (hlo : lo.toNat ≤ sp.toNat)
    (hq : q.toNat = bp.toNat + 4 * o) (hbp : sp.toNat + nd = bp.toNat + 4 * o + 4 * k)
    (hk : 4 * (k + o) + 48 ≤ nd) :
    memRegion lo (q.toNat - lo.toNat) =
      memRegion lo (sp.toNat - lo.toNat) ∗ (memRegion sp (nd - 48 - 4 * (k + o)) ∗
        (memRegion (bp - 48#64) 8 ∗ memRegion (bp - 40#64) 8 ∗ memRegion (bp - 32#64) 8 ∗
          memRegion (bp - 24#64) 8 ∗ memRegion (bp - 16#64) 8 ∗ memRegion (bp - 8#64) 8 ∗
          memRegion bp (4 * o))) := by
  have hqL := q.isLt
  have t48 : (bp - 48#64).toNat = sp.toNat + (nd - 48 - 4 * (k + o)) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t40 : (bp - 40#64).toNat = (bp - 48#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t32 : (bp - 32#64).toNat = (bp - 40#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t24 : (bp - 24#64).toNat = (bp - 32#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t16 : (bp - 16#64).toNat = (bp - 24#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t8 : (bp - 8#64).toNat = (bp - 16#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have t0 : bp.toNat = (bp - 8#64).toNat + 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [mr_cons lo sp (sp.toNat - lo.toNat) (q.toNat - lo.toNat) (by omega) (by omega) (by omega),
    show q.toNat - lo.toNat - (sp.toNat - lo.toNat) = nd - 48 - 4 * (k + o) + (48 + 4 * o) by omega,
    mr_cons sp (bp - 48#64) (nd - 48 - 4 * (k + o)) _ t48 (by omega) (by omega),
    show nd - 48 - 4 * (k + o) + (48 + 4 * o) - (nd - 48 - 4 * (k + o)) = 48 + 4 * o by omega,
    mr_cons (bp - 48#64) (bp - 40#64) 8 (48 + 4 * o) t40 (by omega) (by omega),
    mr_cons (bp - 40#64) (bp - 32#64) 8 (48 + 4 * o - 8) t32 (by omega) (by omega),
    mr_cons (bp - 32#64) (bp - 24#64) 8 (48 + 4 * o - 8 - 8) t24 (by omega) (by omega),
    mr_cons (bp - 24#64) (bp - 16#64) 8 (48 + 4 * o - 8 - 8 - 8) t16 (by omega) (by omega),
    mr_cons (bp - 16#64) (bp - 8#64) 8 (48 + 4 * o - 8 - 8 - 8 - 8) t8 (by omega) (by omega),
    mr_cons (bp - 8#64) bp 8 (48 + 4 * o - 8 - 8 - 8 - 8 - 8) t0 (by omega) (by omega),
    show 48 + 4 * o - 8 - 8 - 8 - 8 - 8 - 8 = 4 * o by omega]

section

variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (probeT : EnvV → Bool → Handle → RM (Option Handle))

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (_hlen : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (_hfill : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE)
    (hv : ∃ f a, v = .app f a) :
    (cuts L W K probeT n y R ra t v).Region ((bodyC L W K n).Outcome 0 y R ra t) .app := by
  obtain ⟨f0, a0, rfl⟩ := hv
  xenter hk
  obtain ⟨hsp0, hdf, hkept, h14, h15, hbx, h12, h13, hax, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
    hv0, hrep, hacc⟩ := hpre
  delta ArmMem at hmem ⊢
  simp only [KCells_eq] at hmem ⊢
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hrsp := s.regs.rsp.toBitVec.isLt
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 88 := by
    rw [hsp0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
  have hwB : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := h15' ▸ hacc.1.2.1
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ hacc.1.1
  rw [← hsp0, ← h15', ← h14', knotWords_eq]
  have hlv0 : LiveE y.σ.store y.a.i := by unfold LiveE; rw [hv0]; rfl
  have hwr : WrOK y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) := harea.2.2.within (by
    rw [BitVec.sub_self, BitVec.toNat_zero]; unfold cStackSlack at hslack; omega)
  xrun hk stops ["infer_body__sp"]
  refine ConLecheX86.Hand.Prove.F5.SpWalkR.sp_exit (hb_b27s hk) (hb_b27t3 hk) (hb_b27t2 hk) (hb_b27t1 hk)
    (hb_b27k hk) rfl (he_b27k k) ⟨y.σ.store, y.x.img, y.a.i⟩ y.lo y.lim
    (KRest (ConLecheX86.F2.Prove.F7.KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗
      (ConLecheX86.Prove.F7.FuelCell s.regs.r14.toBitVec y.φ ∗ TowerCell s.regs.r14.toBitVec y.e) ∗ (BFrame ra t ∗ R))
    (zx32 hbx hi32) ⟨f0, a0, hv0⟩ hok (RdOK.within_wr hwB (by simp)) hwS
    (by unfold cStackSlack at hslack; omega)
    (by show y.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack; omega) hwr
    (fun m hm => SepProp.Satisfies.mono (by xent) hm) ?_ ?_
  ·
    intro s' hK' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted
      (hK'.2.2.2.2.2.2.2.2.2.2.1.trans h14) (hK'.2.2.2.2.2.2.2.2.2.2.2.1.trans h15)
      (hK'.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hdf) Kept.intro (end_any hm' (by xent))))
  intro s1 args hd hargs hnum hfn hlhd hdih hle hrsiT hloq hrspT hlimT
  simp only at hrsiT hrspT hargs hnum hfn hlhd hle
  xstep 1
  xstep 1
  xstep 1
  xstep 1
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) Kept.intro (end_any hm (by xent))
  rename_i hb1
  xstep 11
  have hQ := s1.regs.rsi.toBitVec.isLt
  have hW := s1.regs.rsp.toBitVec.isLt
  have h48x : 48 ≤ s1.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslack; omega
  have hlimW : y.lim.toNat ≤ s1.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hb1
    omega
  have e1 : s.regs.rsp.toBitVec - s1.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * args.length) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e2 := and4_eq (l := args.length) (by omega)
  have e3 : s.regs.rsp.toBitVec - (s1.regs.rsp.toBitVec - 48#64) =
      BitVec.ofNat 64 (16 * ((args.length + 3) / 4) + 48) :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e4 := shr2_eq (a := args.length % 2) (by omega)
  have e5 : (BitVec.ofNat 64 (4 * (args.length % 2)) + BitVec.ofNat 64 (4 * args.length)) >>> 2 =
      BitVec.ofNat 64 (args.length + args.length % 2) := by
    rw [show BitVec.ofNat 64 (4 * (args.length % 2)) + BitVec.ofNat 64 (4 * args.length) =
      BitVec.ofNat 64 (4 * (args.length + args.length % 2)) from
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact shr2_eq (by omega)
  rw [e1, e2, e5, e4, e3]
  have hbpN : (s1.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * (args.length % 2))).toNat =
      s1.regs.rsi.toBitVec.toNat - 4 * (args.length % 2) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega
  have hspN1 : (s1.regs.rsp.toBitVec - 48#64).toNat = s1.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  generalize hbpv : s1.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * (args.length % 2)) = bp at hbpN ⊢
  generalize hspv : s1.regs.rsp.toBitVec - 48#64 = sp at hspN1 ⊢
  generalize hnd : 16 * ((args.length + 3) / 4) + 48 = nd
  generalize ho : args.length % 2 = o at hbpN ⊢
  rw [buf_split630 (sp := sp) (bp := bp) (nd := nd) (k := args.length) (o := o)
    (by unfold cStackSlack at hslack; omega) (by omega) (by omega) (by omega)]
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono (by xent) hm)
    (wpS_open_words (a := bp) (k := o) (by omega) fun pad hpad => ?_)
  xrun hk
  have hlo0 : y.lo.toNat + 0 + 8 ≤ sp.toNat := by unfold cStackSlack at hslack; omega
  have harea8 : StackArea y.lo (sp - 8#64) := area_in harea
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; unfold cStackSlack at hslack; omega)
    (by rw [sub_toNat (by unfold cStackSlack at hslack; omega)]; omega)
  have hal' : sp.toNat % 16 = 0 := by omega
  have hf32 : y.a.f.toNat < 2 ^ 32 := by cases y.a.f <;> decide
  xcallK hKM.infer with (kargs W y y.x y.σ y.φ (⟨hd, y.a.f, y.a.d⟩ : HFD)) (frame := F2)
  case hmem =>
    simp only [KAt, KCells_eq, knotWords_eq]
    rw [← h14', ← h15']
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨hdih, zx32 h13 hf32, h12, hlhd⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s3 tf σ1 x1 φ1 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    simp only [KAt, KCells_eq]
    rw [← h14', ← h15']
    obtain ⟨hax3, hlv3⟩ := hres3
    have hm3' : (if y.a.f = true then (K y.fe n y.e).inferIO y.a.d hd else (K y.fe n y.e).infer y.a.d hd) y.σ
        = .ok (tf, σ1) := hm3
    have hax3' : s3.regs.rax.toBitVec.toNat = tf := hax3
    have htf32 : tf < 2 ^ 32 := hlv3.lt32 hrep3.1.wf
    have hrbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = tf := zx32 hax3' htf32
    have hAO : ArgsOK σ1.store o (pad.map BitVec.toNat ++ args) := by
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_append.1 ha with h | h
        · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h
          exact b.isLt
        · exact (args_live hok.wf hlv0 hargs a h).lt32 hok.wf
      · rw [List.drop_left' (by simp [hpad])]
        exact fun a ha => (args_live hok.wf hlv0 hargs a ha).ext hext3
    have hoN : (BitVec.ofNat 64 o).toNat = o := by simp only [BitVec.toNat_ofNat]; omega
    have hlenG : (pad.map BitVec.toNat ++ args).length = args.length + o := by
      simp only [List.length_append, List.length_map, hpad]; omega
    have hpm : List.map (BitVec.ofNat 32) (List.map BitVec.toNat pad) = pad := by
      rw [List.map_map]
      refine (List.map_congr_left (fun b _ => ?_)).trans (List.map_id pad)
      simp
    have hbq : bp + BitVec.ofNat 64 (4 * o) = s1.regs.rsi.toBitVec :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hbpE : bp = sp + BitVec.ofNat 64 (nd - 4 * (pad.map BitVec.toNat ++ args).length) :=
      BitVec.eq_of_toNat_eq (by rw [hlenG]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    xrun hk
    case ht =>
      rename_i hb0
      have hf : y.a.f = true := resB_true h13 hb0
      rw [ite_eq_left hf] at hm3'
      xcut (.sio ⟨pad.map BitVec.toNat ++ args, nd, o, σ1, x1, φ1⟩)
      case pre =>
        refine ⟨⟨hbpE, ?_, rfl, Kept.intro, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, hAO, hrep3, hgeo3, hext3, hφ3, hext3_pk, hacc.of_geom hgeo3⟩, hf, ?_⟩
        · show sp.toNat + nd = t.regs.rsp.toBitVec.toNat - 88
          omega
        · show nd % 16 = 0
          omega
        · show 4 * (pad.map BitVec.toNat ++ args).length + 48 ≤ nd
          rw [hlenG]; omega
        · show y.lim.toNat ≤ sp.toNat
          omega
        · show o ≤ (BitVec.ofNat 64 o).toNat
          omega
        · show (BitVec.ofNat 64 o).toNat ≤ (pad.map BitVec.toNat ++ args).length
          rw [hlenG]; omega
        · show LiveE σ1.store (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
          rw [hrbx]; exact hlv3
        show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
          else inferBodyWHF2 L y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = inferSpineIOHF2 (K y.fe n y.e) y.a.d
            (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
            (pend W ⟨pad.map BitVec.toNat ++ args, nd, o, σ1, x1, φ1⟩ (BitVec.ofNat 64 o).toNat)
            ((pad.map BitVec.toNat ++ args).drop (BitVec.ofNat 64 o).toNat) σ1
        rw [ite_eq_left hf, hrbx, bodyIO_app (K y.fe n y.e) y.fe y.a.d hv0 hfn hargs hm3', hoN,
          List.drop_left' (by simp [hpad])]
        simp only [pend, accOf_self]
        all_goals rfl
      case mem =>
        simp only [LoopMem, KCells_eq, free24]
        rw [← h15', ← h14', List.map_append, hpm, X86WP.Heap.WordList.words32_append, hpad, hbq, hlenG]
        xsep hm
      case meas =>
        show 4294967296 * (4 * ((pad.map BitVec.toNat ++ args).length - (BitVec.ofNat 64 o).toNat) + 3) < 2 ^ 72
        rw [hlenG, hoN, Nat.add_sub_cancel]
        have h32 : args.length < 2 ^ 32 := Nat.lt_of_le_of_lt hle hi32
        omega
    rename_i hb0
    have hf : y.a.f = false := resB_false h13 hb0
    rw [ite_eq_right (by rw [hf]; decide)] at hm3'
    xcut (.sl ⟨pad.map BitVec.toNat ++ args, nd, o, σ1, x1, φ1⟩)
    case pre =>
      refine ⟨⟨hbpE, ?_, rfl, Kept.intro, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, hAO, hrep3, hgeo3, hext3, hφ3, hext3_pk, hacc.of_geom hgeo3⟩, hf, ?_⟩
      · show sp.toNat + nd = t.regs.rsp.toBitVec.toNat - 88
        omega
      · show nd % 16 = 0
        omega
      · show 4 * (pad.map BitVec.toNat ++ args).length + 48 ≤ nd
        rw [hlenG]; omega
      · show y.lim.toNat ≤ sp.toNat
        omega
      · show o ≤ (BitVec.ofNat 64 o).toNat
        omega
      · show (BitVec.ofNat 64 o).toNat ≤ (pad.map BitVec.toNat ++ args).length
        rw [hlenG]; omega
      · show LiveE σ1.store (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
        rw [hrbx]; exact hlv3
      show (if y.a.f = true then inferBodyIOHF2 (K y.fe n y.e) y.fe y.a.d y.a.i
        else inferBodyWHF2 L y.e (K y.fe n y.e) y.fe y.a.d y.a.i) y.σ = spW L W K n y
          (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat
          (pend W ⟨pad.map BitVec.toNat ++ args, nd, o, σ1, x1, φ1⟩ (BitVec.ofNat 64 o).toNat)
          ((pad.map BitVec.toNat ++ args).drop (BitVec.ofNat 64 o).toNat) σ1
      rw [ite_eq_right (by rw [hf]; decide), hrbx, bodyW_app (K y.fe n y.e) y.fe y.a.d L y.e hv0 hfn hargs hm3', hoN,
        List.drop_left' (by simp [hpad])]
      simp only [pend, accOf_self]
      all_goals rfl
    case mem =>
      simp only [LoopMem, KCells_eq, free24]
      rw [← h15', ← h14', List.map_append, hpm, X86WP.Heap.WordList.words32_append, hpad, hbq, hlenG]
      xsep hm
    case meas =>
      show 4294967296 * (4 * ((pad.map BitVec.toNat ++ args).length - (BitVec.ofNat 64 o).toNat) + 4) < 2 ^ 72
      rw [hlenG, hoN, Nat.add_sub_cancel]
      have h32 : args.length < 2 ^ 32 := Nat.lt_of_le_of_lt hle hi32
      omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.App
