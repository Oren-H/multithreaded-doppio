import ConLecheX86.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Prove.F11.G4.Part144.MtRO
import ConLecheX86.Prove.F11.TierLend

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.Prove.F11.G4.Part144.ConclB

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144.MinorTy (u32s)

/-! ## The u32 cells of a handle list (calls 6 and 8) -/

section U32

/-- As many cells as handles. -/
theorem cb_u32s_length (hs : List Handle) : (u32s hs).length = hs.length := List.length_map ..

/-- **Handles below `2 ^ 32` read back out of their u32 cells**: the first pure part of `HsRO`. -/
theorem cb_u32s_toNat : ∀ (hs : List Handle), (∀ h ∈ hs, h < 2 ^ 32) →
    List.map BitVec.toNat (u32s hs) = hs := by
  intro hs
  induction hs with
  | nil => intro _; rfl
  | cons h hs ih =>
    intro hb
    have h1 : (BitVec.ofNat 32 h).toNat = h := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hb h (List.mem_cons_self ..))
    simp only [u32s, List.map_cons, h1, ih (fun g hg => hb g (List.mem_cons_of_mem _ hg))]

variable [XHost]

omit [XHost] in
/-- **A W_IB list lends its cells read-only.** -/
theorem cb_lends_u32s (L : BitVec 64) (hs : List Handle) :
    Lends (IbList L (u32s hs)) (pointsToWords32RO L (u32s hs)) :=
  lends_words32 L (u32s hs)

/-- **`mk_app_n`'s argument cells out of the lent cells**: closes `hx` of the lending rule with `X = emp`. -/
theorem cb_hsRO_of_lent {L : BitVec 64} {hs : List Handle} (h32 : ∀ h ∈ hs, h < 2 ^ 32)
    (hrd : RdOK L (4 * hs.length)) :
    pointsToWords32RO L (u32s hs) ∗ SepProp.emp ⊢ HsRO L hs := by
  rw [sepConj_emp]
  refine SepProp.entails_trans
    (SepProp.pure_intro (φ := List.map BitVec.toNat (u32s hs) = hs ∧ RdOK L (4 * (u32s hs).length))
      ⟨cb_u32s_toNat hs h32, by rw [cb_u32s_length]; exact hrd⟩) ?_
  unfold HsRO
  exact SepProp.sepExists_intro (P := fun vs : List (BitVec 32) =>
    ⌜List.map BitVec.toNat vs = hs ∧ RdOK L (4 * vs.length)⌝ ∗ pointsToWords32RO L vs) (u32s hs)

omit [XHost] in
/-- The cells of `mk_app_n` at the start index `0` sit at the base itself (calls 5 and 6). -/
theorem cb_base_zero (L : BitVec 64) : L + BitVec.ofNat 64 (4 * 0) = L := by
  first
    | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    | (show L + 0#64 = L; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    | simp

end U32

/-! ## The six scratch slots of the frame -/

section Frame

variable [XHost]

end Frame

/-! ## What the calls leave in the model (calls 6, 8 and 9) -/

/-- The two reductions of `Except`'s bind, as rewrites (`WalkPureAux.ok_bind` has the first one; the second
has no home in the tree and `Except.noConfusion` does not see through the unreduced bind). -/
theorem cb_ok_bind {ε α β : Type} (a : α) (g : α → Except ε β) : (Except.ok a >>= g) = g a := rfl

theorem cb_error_bind {ε α β : Type} (e : ε) (g : α → Except ε β) :
    (Except.error e >>= g) = Except.error e := rfl

section Model

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
/-- **A run of a bind that answered `ok`, split into its two runs.** -/
theorem cb_run_bind_split {α β : Type} {x : AM σ α} {f : α → AM σ β} {s0 s2 : σ} {w : β}
    (h : (x >>= f).run s0 = .ok (w, s2)) :
    ∃ (v : α) (s1 : σ), x.run s0 = .ok (v, s1) ∧ (f v).run s1 = .ok (w, s2) := by
  rw [StateT.run_bind] at h
  match hx : x.run s0 with
  | .error e =>
    rw [hx, cb_error_bind] at h
    simp at h
  | .ok (v, s1) =>
    refine ⟨v, s1, rfl, ?_⟩
    rw [hx, cb_ok_bind] at h
    exact h

end Model

/-! ## The tier: `st_mk_app`'s model is the tier's `internE` (call 9) -/

section Tier

variable (T : TierI)

end Tier

/-! ## Reading a number back out of a frame slot (call 7), and a handle through `%eax` -/

/-- **A number stored whole in a frame slot reads back**: `movq 0(%rsp), %rsi` at call 7 loads
`BitVec.ofNat 64 a.a.c`, and `motVarSig.regs` asks for `rsi.toNat = a.a.c`. -/
theorem cb_ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem cb_setWidth_handle {h : Handle} (h32 : h < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 h))).toNat = h := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
    BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h32 (by lia)), Nat.mod_eq_of_lt h32]

/-! ## The `all` array (call 10) -/

section Alloc

/-- `ib_alloc` never hands out less than it was asked for. -/
theorem cb_round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; lia

/-- What it hands out is 8-aligned. -/
theorem cb_round8_mod (n : Nat) : round8 n % 8 = 0 := by unfold round8; lia

/-- And at most seven bytes more. -/
theorem cb_round8_lt (n : Nat) : round8 n < n + 8 := by unfold round8; lia

variable [XHost]

omit [XHost] in
/-- **The `all` array out of `ib_alloc`'s bytes**: the `cp1` cut at `j = 0` asks for the empty W_IB list at
the array's base, the `4 (nF + l)` bytes of the array, and the padding above it up to the room's new top. The
`memRegion` `ib_alloc` handed out is exactly those three (`IbList allA (u32s []) = emp`). -/
theorem cb_alloc_all (allA : BitVec 64) (m : Nat) {rt : BitVec 64}
    (hrt : rt.toNat = allA.toNat + round8 m) (hw : allA.toNat + round8 m < 2 ^ 64) :
    memRegion allA (round8 m) ⊢
      (IbList allA (u32s ([] : List Handle)) ∗
          memRegion (allA + BitVec.ofNat 64 (4 * 0)) (m - 4 * 0)) ∗
        memRegion (allA + BitVec.ofNat 64 m) (rt.toNat - (allA.toNat + m)) := by
  have hge := cb_round8_ge m
  have hw' : allA.toNat + round8 m < 2 ^ 64 := hw
  obtain ⟨k, hk⟩ : ∃ k, round8 m = m + k := ⟨round8 m - m, by lia⟩
  have hsplit : memRegion allA (round8 m)
      = memRegion allA m ∗ memRegion (allA + BitVec.ofNat 64 m) k := by
    rw [hk, memRegion_split allA m k (by lia)]
  rw [hsplit, cb_base_zero allA, show m - 4 * 0 = m from by lia,
    show IbList allA (u32s ([] : List Handle)) = SepProp.emp from rfl, emp_sepConj,
    show rt.toNat - (allA.toNat + m) = k from by lia]
  exact Entails.refl _

end Alloc

section Lend

variable (T : TierI) [XHost]

end Lend

section Calls89

variable [XHost] (T : TierI)

omit [XHost] in
/-- `callEntry` moves only `rsp` and the return slot: `rdx` as it was. -/
theorem cb_callEntry_rdx (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rdx = s.regs.rdx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
/-- `callEntry` moves only `rsp` and the return slot: `rcx` as it was. -/
theorem cb_callEntry_rcx (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rcx = s.regs.rcx := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
/-- `callEntry` moves only `rsp` and the return slot: `rdi` as it was. -/
theorem cb_callEntry_rdi (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
/-- `callEntry` moves only `rsp` and the return slot: `rsi` as it was. -/
theorem cb_callEntry_rsi (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem cb_drop_count' (hs : List Handle) (n : Nat) : (hs.drop n).length = hs.length - n :=
  List.length_drop ..

theorem cb_calls89_regs {s : MachineData} {σ : RState} {mc : Handle} {buf : BitVec 64}
    {ra : List Handle} {nPc n : Nat}
    (hdi : s.regs.rdi.toBitVec.toNat = mc) (hsi : s.regs.rsi.toBitVec = buf)
    (hdx : s.regs.rdx.toBitVec.toNat = nPc) (hcx : s.regs.rcx.toBitVec.toNat = n)
    (hn : n = ra.length)
    (hlmc : LiveE σ.store mc) (hlra : ∀ c ∈ ra, LiveE σ.store c) :
    AnA.regs σ ⟨mc, buf, nPc, ra.drop nPc⟩ (callEntry s 0).noMem := by
  refine ⟨?_, ?_, ?_, ?_, hlmc, fun c hc => hlra c (List.mem_of_mem_drop hc)⟩
  · rw [cb_callEntry_rdi]; exact hdi
  · rw [cb_callEntry_rsi]; exact hsi
  · rw [cb_callEntry_rdx]; exact hdx
  · rw [cb_callEntry_rcx, cb_callEntry_rdx, hcx, hdx]
    have hd : (ra.drop nPc).length = ra.length - nPc := cb_drop_count' ra nPc
    show (ra.drop nPc).length = n - nPc
    lia

end Calls89

end ConLecheX86.Prove.F11.G4.Part144.ConclB
