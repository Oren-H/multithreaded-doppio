import ConLecheX86.Prove.Env.InstallW
import ConLecheX86.Prove.Env.InstallQuot
import ConLecheX86.Prove.Env.InstallBlockV
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Env.BlockLit
import X86WP.Heap.Store
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg StoreImgOK StoreCells StoreAcc HotCells HotOK pack)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (WkSlots LitView WkLitNames instStep LitInv litInv_entry litInv_step lit_step
  hsl_wk)
open ConLecheX86.Prove.Env.Halves (halves join32 length_join32 u32At_join32)
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Env.InstallBlock (vcells)

namespace ConLecheX86.Prove.Env.InstallV

/-! ## A consequence rule whose post may use the machine contract's `res` -/

section Refine
open X86WP.Heap.SepProp
open Std Std.ExtHashMap
variable {α β : Type}

theorem meets_refine_res [XHost] {c1 : Contract α} {c2 : Contract β} {d : Nat} {entry : Int64}
    (h : c1.Meets d entry)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem →
      c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧
        c1.acc x t.noMem ∧
        (∀ s, c1.res x t.noMem s → (c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s)) ∧
        (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧
        (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s)) :
    c2.Meets d entry := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (sep_mono (fun _ h => h)
    (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by
    rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine h.use (x := x) (R := F ∗ R) ⟨hal, hdf, sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => SepProp.Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk ?_
  intro st ho
  apply Eventually.done
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩
  · refine Or.inl ⟨hpc, ⟨h1, h2, h3, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _ hr)
  · refine Or.inr ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hany⟩
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)

end Refine

/-! ## Small facts -/

theorem getD_app_left {γ : Type} {l l' : List γ} {n : Nat} (d : γ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {γ : Type} (l l' : List γ) (n : Nat) (d : γ) :
    (l ++ l').getD (l.length + n) d = l'.getD n d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem getD_take_lt {γ : Type} (l : List γ) {n m : Nat} (d : γ) (h : m < n) : (l.take n).getD m d = l.getD m d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem fld_extract (w : BitVec 64) (lo : Nat) :
    ConLecheX86.Prove.Store.fld w lo 32 = (w.extractLsb' lo 32).toNat := by
  unfold ConLecheX86.Prove.Store.fld
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem lim_eq (eb : BitVec 64) (a b : Nat) :
    eb + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) = eb + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]

theorem eb_split (eb : BitVec 64) (ews : List (BitVec 64)) (et : Nat) (het : et ≤ ews.length) :
    (eb ↦₆₄* ews) = (eb ↦₆₄* ews.take et) ∗ ((eb + BitVec.ofNat 64 (8 * et)) ↦₆₄* ews.drop et) := by
  have h := X86WP.Heap.WordList.words_append eb (ews.take et) (ews.drop et)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left het] at h
  exact h

/-! ## The store and the view after `setLitRes` -/

/-! ## The kind registers and the lps list -/

def KindRegs (k x : Nat) (w3 : BitVec 64) : CInfoH → Prop
  | .axiomInfo _ => k % 256 = 1
  | .thmInfo _ => k % 256 = 3 ∧ x = 0
  | .defnInfo _ v h => k % 256 = 2 ∧ k / 256 % 256 = hintCode h ∧ x = v ∧ ∀ n, h = .regular n → w3.toNat = n
  | .ctorInfo _ np nf ind => k % 256 = 5 ∧ x = ind ∧ w3 = pack np nf ∧ np < 2 ^ 32 ∧ nf < 2 ^ 32
  | _ => False

/-- The kind's words of a CREC whose c0, c2, c3 are `pack k s`, `pack ty x`, `w3`. -/
theorem kindAt_regs {ws : List (BitVec 64)} {lim o k x s ty : Nat} {w3 : BitVec 64} {c : CInfoH}
    (h0 : ws.getD o 0 = pack k s) (h2 : ws.getD (o + 2) 0 = pack ty x) (h3 : ws.getD (o + 3) 0 = w3)
    (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) (hty : ty < 2 ^ 32) (hx : x < 2 ^ 32) (hr : KindRegs k x w3 c) :
    KindAt ws lim o c := by
  cases c with
  | axiomInfo v => exact kindAt_axiom v h0 hk hs hr
  | thmInfo v => exact kindAt_thm v h0 hk hs hr.1
  | defnInfo v value hint =>
    obtain ⟨hkd, hh, hval, hreg⟩ := hr
    exact kindAt_defn v value hint h0 h2 hk hs hty hx hkd hh hval (fun n hn => by rw [h3]; exact hreg n hn)
  | ctorInfo v np nf ind =>
    obtain ⟨hkd, hind, hw3, hnp, hnf⟩ := hr
    exact kindAt_ctor v np nf ind h0 h2 (by rw [h3, hw3]) hk hs hty hx hnp hnf hkd hind
  | indInfo _ _ => exact hr.elim
  | recInfo _ _ _ _ _ => exact hr.elim

/-- **The u32 cells at `rsi` hold the level parameters**: the count, then the handles. -/
def LsOK (ls : List (BitVec 32)) (lps : List Handle) : Prop :=
  (ls.getD 0 0#32).toNat = lps.length ∧ lps.length + 1 ≤ ls.length ∧
    ∀ i (hi : i < lps.length), (ls.getD (i + 1) 0#32).toNat = lps[i]

/-! ## The ghost values and the contract -/

namespace CvVArgs

end CvVArgs

variable [XHost]

/-! ## The cells -/

/-! ## The model side -/

omit [XHost] in
/-- **A record of a cv kind lies in its tile**: its level list at
word 6 fills the words after the header, an axiom, definition, theorem or constructor record has no other tail,
and its kind byte is not a REC's, so no rule asks for a fire record. -/
theorem laid_cv {ws : List (BitVec 64)} {o k x : Nat} {w3 : BitVec 64} {c : CInfoH} (hkind : KindRegs k x w3 c)
    (h6 : 6 ≤ crecSize ws o) (hl : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32 = o + 6)
    (hsz : o + 6 + listWords c.cv.lps.length ≤ o + crecSize ws o) (hk : kindOf ws o = ckOf c) :
    ConLecheX86.Prove.Env.Laid.LaidOut ws o c := by
  have hk6 : kindOf ws o ≠ 6 := by
    rw [hk]; cases c <;> first | decide | exact False.elim hkind | simp [ckOf]
  refine ⟨⟨h6, Or.inr (Or.inr ⟨by omega, by rw [hl]; exact hsz⟩), ?_, ?_⟩,
    ConLecheX86.Prove.Env.Laid.fireAtW_of_kind hk6, ConLecheX86.Prove.Env.Laid.fireNamed_of_kind hk6⟩
  · cases c <;> first | exact trivial | exact False.elim hkind
  · cases c <;> first | exact List.pairwise_singleton _ _ | exact False.elim hkind | simp [ConLecheX86.Prove.Env.Laid.TailsApart, ConLecheX86.Prove.Env.Laid.tailRuns]

/-! ## The contract is met -/

end ConLecheX86.Prove.Env.InstallV
