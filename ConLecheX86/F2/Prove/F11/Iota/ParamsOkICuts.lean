import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkIModel
import ConLecheX86.F2.Prove.F11.Iota.ParamsOkCode
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.Blk.RbRO2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.ParamsOkI

open_if_ns ConLecheX86.Prove.F11 ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Blk

/-! ## Block facts -/

theorem ciWords_ge (c : CInfoH) : 4 ≤ ciWords c := by
  cases c <;> simp only [ciWords] <;> omega

theorem ciWords_of_ne3 {c : CInfoH} (h : ciKind c ≠ 3) : ciWords c = 4 := by
  cases c <;> first | rfl | exact absurd rfl h

theorem membersWords_ge : ∀ l : List CInfoH, 4 * l.length ≤ membersWords l
  | [] => by simp [membersWords]
  | c :: l => by
    have := ciWords_ge c
    have := membersWords_ge l
    simp only [membersWords, List.length_cons]; omega

theorem member_at {ws : List (BitVec 64)} {top : Nat} :
    ∀ (l : List CInfoH) (p k : Nat), MembersAt ws top p l →
      (∀ j (hj : j < l.length), j < k → ciKind l[j] ≠ 3) →
      ∀ i (hi : i < l.length), i < k → MemberAt ws top (p + 4 * i) l[i]
  | [], _, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | c :: l, p, k, hm, hk, i, hi, hik => by
    obtain ⟨hc, hl⟩ := hm
    cases i with
    | zero => simpa using hc
    | succ i =>
      have h0 : ciKind c ≠ 3 := hk 0 (by simp) (by omega)
      rw [ciWords_of_ne3 h0] at hl
      have := member_at l (p + 4) (k - 1) hl
        (fun j hj hjk => hk (j + 1) (by simp; omega) (by omega)) i (by simpa using hi) (by omega)
      rw [show p + 4 * (i + 1) = p + 4 + 4 * i by omega]
      exact this

theorem kind1 {c : CInfoH} (h : ciKind c = 1) : ∃ cv caps, c = .indInfo cv caps := by
  cases c <;> simp [ciKind] at h
  exact ⟨_, _, rfl⟩

theorem kind2 {c : CInfoH} (h : ciKind c = 2) : ∃ cv nP nF Ty, c = .ctorInfo cv nP nF Ty := by
  cases c <;> simp [ciKind] at h
  exact ⟨_, _, _, _, rfl⟩

/-- What the walk uses of the block at word `o`: the counts, the kinds, the members' words, the bounds. -/
structure BF (x : RbA) : Prop where
  nT : x.nT < 2 ^ 16
  nC : x.nC < 2 ^ 16
  ln : x.nT + x.nC ≤ x.block.length
  kind : ∀ i (hi : i < x.block.length),
    ciKind x.block[i] = if i < x.nT then 1 else if i < x.nT + x.nC then 2 else 3
  top : x.o + 1 + 4 * (x.nT + x.nC) ≤ x.b.bw.length
  mem : ∀ i (hi : i < x.block.length), i < x.nT + x.nC → MemberAt x.b.bw x.b.top (x.o + 1 + 4 * i) x.block[i]
  o32 : x.o < 2 ^ 32
  bnd : x.b.bb.toNat + 8 * x.b.bw.length < 2 ^ 64

theorem BF.of {σ : RState} {x : RbA} {t : MachineData} (h : RbA.regs σ x t) (ho : x.o < 2 ^ 32) : BF x := by
  obtain ⟨-, -, -, -, ⟨nT, nC, nR, hT, hC, hR, hlen, hhw, hk, htop, hms⟩, htl, hbnd, -⟩ := h
  have e1 : x.nT = nT := by
    show (x.b.bw.getD x.o 0#64).toNat % 2 ^ 16 = nT
    rw [hhw]; omega
  have e2 : x.nC = nC := by
    show (x.b.bw.getD x.o 0#64).toNat / 2 ^ 16 % 2 ^ 16 = nC
    rw [hhw]; omega
  have hmw := membersWords_ge x.block
  refine ⟨by omega, by omega, by omega, ?_, by omega, ?_, ho, hbnd⟩
  · intro i hi; rw [e1, e2]; exact hk i hi
  · intro i hi hik
    refine member_at x.block (x.o + 1) (x.nT + x.nC) hms (fun j hj hjk => ?_) i hi hik
    rw [hk j hj]
    have : j < nT + nC := by omega
    split <;> (try split) <;> omega

theorem BF.ty {x : RbA} (hb : BF x) {i : Nat} (hi : i < x.nT) :
    ∃ cv caps, x.block[i]? = some (.indInfo cv caps) ∧
      (x.b.bw.getD (x.o + 1 + 4 * i + 2) 0#64).toNat = cv.type := by
  have hil : i < x.block.length := by have := hb.ln; omega
  have hk := hb.kind i hil
  rw [if_pos hi] at hk
  obtain ⟨cv, caps, he⟩ := kind1 hk
  have hm := hb.mem i hil (by omega)
  rw [he] at hm
  obtain ⟨-, -, ⟨-, -, hty⟩, -⟩ := hm
  exact ⟨cv, caps, by rw [List.getElem?_eq_getElem hil, he], hty⟩

theorem BF.ctor {x : RbA} (hb : BF x) {j : Nat} (hj : j < x.nC) :
    ∃ cv nP nF Ty, x.block[x.nT + j]? = some (.ctorInfo cv nP nF Ty) ∧
      (x.b.bw.getD (x.o + 1 + 4 * (x.nT + j) + 3) 0#64).toNat = nP + 2 ^ 32 * nF ∧ nP < 2 ^ 32 := by
  have hil : x.nT + j < x.block.length := by have := hb.ln; omega
  have hk := hb.kind (x.nT + j) hil
  rw [if_neg (by omega), if_pos (by omega)] at hk
  obtain ⟨cv, nP, nF, Ty, he⟩ := kind2 hk
  have hm := hb.mem (x.nT + j) hil (by omega)
  rw [he] at hm
  obtain ⟨-, -, -, h3, h32⟩ := hm
  exact ⟨cv, nP, nF, Ty, by rw [List.getElem?_eq_getElem hil, he], h3, h32⟩

theorem BF.recs {x : RbA} (hb : BF x) : ∀ c ∈ x.block.drop (x.nT + x.nC), ciKind c = 3 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [List.getElem_drop]
  have hil : x.nT + x.nC + i < x.block.length := by simp at hi; omega
  rw [hb.kind _ hil, if_neg (by omega), if_neg (by omega)]

/-! ## The cut table -/

variable [XHost] (T : TierI) (nd : Nat)

inductive Cut | entry | types (i : Nat) | tele (i n cur F : Nat) (ty : Handle) | ctors (j : Nat)

/-- What every cut after the entry carries: the call's frame, the contract's facts at the call, the block facts,
`rsi = nP`. -/
def Com (a : IArgs T RbA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    (paramsOkIC32 T nd).args a t ∧ (paramsOkIC32 T nd).acc a t ∧ BF a.a ∧
    s.regs.rsi.toBitVec.toNat = a.a.nPd

def MAt (a : IArgs T RbA) (i : Nat) : Prop :=
  (@indParamsOk RState T.I a.a.nPd a.a.block) a.σ = (@indParamsOk RState T.I a.a.nPd (a.a.block.drop i)) a.σ

def TDone (a : IArgs T RbA) (n cur F : Nat) (ty : Handle) : Prop :=
  ∀ r, (@piSortTeleLen? RState T.I F cur) a.σ = .ok (r, a.σ) →
    (@piSortTeleLen? RState T.I coreWalkFuel ty) a.σ = .ok (r.map (· + n), a.σ)

def TyR (a : IArgs T RbA) (t s : MachineData) (i : Nat) : Prop :=
  Com T nd a t s ∧ s.regs.r9.toBitVec = a.a.hw ∧ i ≤ a.a.nT ∧ s.regs.r8.toBitVec.toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * i) ∧
    s.regs.rcx.toBitVec.toNat = a.a.nT - i ∧ MAt T a i

def TeR (a : IArgs T RbA) (t s : MachineData) (i n cur F : Nat) (ty : Handle) : Prop :=
  Com T nd a t s ∧ s.regs.r9.toBitVec = a.a.hw ∧ i < a.a.nT ∧ s.regs.r8.toBitVec.toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * i) ∧
    s.regs.rcx.toBitVec.toNat = a.a.nT - i ∧ MAt T a i ∧
    s.regs.rdx.toBitVec.toNat = n ∧ s.regs.rax.toBitVec.toNat = cur ∧ LiveE a.σ.store cur ∧ cur < 3 * F ∧
    n + F = coreWalkFuel ∧ (∃ cv caps, a.a.block[i]? = some (.indInfo cv caps) ∧ cv.type = ty) ∧
    TDone T a n cur F ty

def CtR (a : IArgs T RbA) (t s : MachineData) (j : Nat) : Prop :=
  Com T nd a t s ∧ j ≤ a.a.nC ∧
    s.regs.r8.toBitVec.toNat = a.a.b.bb.toNat + 8 * (a.a.o + 1 + 4 * (a.a.nT + j)) ∧
    s.regs.rcx.toBitVec.toNat = a.a.nC - j ∧ MAt T a (a.a.nT + j)

def cuts (a : IArgs T RbA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_params_ok" | .types .. => "ib_params_ok__types" | .tele .. => "ib_params_ok__tele"
    | .ctors .. => "ib_params_ok__ctors"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paramsOkIC32 T nd).args a s ∧ (paramsOkIC32 T nd).acc a s ∧
        (paramsOkIC32 T nd).args a t ∧ (paramsOkIC32 T nd).acc a t
    | .types i => fun s => TyR T nd a t s i
    | .tele i n cur F ty => fun s => TeR T nd a t s i n cur F ty
    | .ctors j => fun s => CtR T nd a t s j
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((paramsOkIC32 T nd).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .types i => fun _ => (a.a.nT - i) * 2 ^ 33 + 2 ^ 17
    | .tele i _ cur _ _ => fun _ => (a.a.nT - i - 1) * 2 ^ 33 + 2 ^ 17 + 1 + cur
    | .ctors j => fun _ => a.a.nC - j

end ConLecheX86.F2.Prove.F11.Iota.ParamsOkI
