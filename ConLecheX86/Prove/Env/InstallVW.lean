import ConLecheX86.Prove.Env.InstallV
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreImg StoreImgOK StoreCells StoreAcc HotCells pack)
open ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (WkSlots LitView WkLitNames instStep)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Env.InstallBlock (vcells)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt DeclAt CVAt LpsAt declTag)

namespace ConLecheX86.Prove.Env.InstallV

def recCI : DeclH → Option CInfoH
  | .defnDecl cv v h => some (.defnInfo cv v h)
  | .thmDecl cv _ => some (.thmInfo cv)
  | .opaqueDecl cv _ => some (.axiomInfo cv)
  | .axiomDecl cv => some (.axiomInfo cv)
  | _ => none

/-- The common data of an installed record: its name and lps list in `w1`, its type in `w2`'s low half. -/
theorem cv_facts {ws : List (BitVec 64)} {top : Nat} {w0 w1 w2 w3 : BitVec 64} {r : DeclH} {c : CInfoH}
    (hd : DeclAt ws top w0 w1 w2 w3 r) (hci : recCI r = some c) (hty : c.cv.type < 2 ^ 32) :
    w1.toNat % 2 ^ 32 = c.cv.name ∧ LpsAt ws top (w1.toNat / 2 ^ 32) c.cv.lps ∧ w2.toNat % 2 ^ 32 = c.cv.type := by
  cases r with
  | axiomDecl cv =>
    cases hci
    obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := hd
    refine ⟨h1, h2, ?_⟩
    show w2.toNat % 2 ^ 32 = cv.type
    have : cv.type < 2 ^ 32 := hty
    rw [h3]; exact Nat.mod_eq_of_lt this
  | defnDecl cv v h =>
    cases hci
    obtain ⟨-, ⟨h1, h2, h3⟩, -, -⟩ := hd
    exact ⟨h1, h2, h3⟩
  | thmDecl cv v =>
    cases hci
    obtain ⟨-, ⟨h1, h2, h3⟩, -, -⟩ := hd
    exact ⟨h1, h2, h3⟩
  | opaqueDecl cv v =>
    cases hci
    obtain ⟨-, ⟨h1, h2, h3⟩, -, -⟩ := hd
    exact ⟨h1, h2, h3⟩
  | quotDecl _ _ => cases hci
  | indDecl _ _ => cases hci

/-! ## The kind registers of each wrapper -/

theorem kind_ax {r : DeclH} {c : CInfoH} (hci : recCI r = some c) (htag : declTag r = 1 ∨ declTag r = 4)
    (rw : List (BitVec 64)) :
    KindRegs (InstallW.kAx.c0 rw) (InstallW.kAx.val rw) (InstallW.kAx.c3 rw) c := by
  cases r with
  | axiomDecl cv => cases hci; show 1 % 256 = 1; rfl
  | opaqueDecl cv v => cases hci; show 1 % 256 = 1; rfl
  | defnDecl _ _ _ => simp [declTag] at htag
  | thmDecl _ _ => simp [declTag] at htag
  | quotDecl _ _ => cases hci
  | indDecl _ _ => cases hci

theorem kind_thm {r : DeclH} {c : CInfoH} (hci : recCI r = some c) (htag : declTag r = 3)
    (rw : List (BitVec 64)) :
    KindRegs (InstallW.kThm.c0 rw) (InstallW.kThm.val rw) (InstallW.kThm.c3 rw) c := by
  cases r with
  | thmDecl cv v => cases hci; show 3 % 256 = 3 ∧ (0 : Nat) = 0; exact ⟨rfl, rfl⟩
  | axiomDecl _ => simp [declTag] at htag
  | opaqueDecl _ _ => simp [declTag] at htag
  | defnDecl _ _ _ => simp [declTag] at htag
  | quotDecl _ _ => cases hci
  | indDecl _ _ => cases hci

theorem hintCode_eq (h : ReducibilityHint) : ConLecheX86.Prove.F1.Decl.hintCode h = hintCode h := by
  cases h <;> rfl

theorem kind_defn {ws : List (BitVec 64)} {top : Nat} {rw : List (BitVec 64)} {r : DeclH} {c : CInfoH}
    (hd : DeclAt ws top (rw.getD 0 0#64) (rw.getD 1 0#64) (rw.getD 2 0#64) (rw.getD 3 0#64) r)
    (hci : recCI r = some c) (htag : declTag r = 2) :
    KindRegs (InstallW.kDefn.c0 rw) (InstallW.kDefn.val rw) (InstallW.kDefn.c3 rw) c := by
  cases r with
  | defnDecl cv v h =>
    cases hci
    obtain ⟨h0, -, h2, h3⟩ := hd
    have hc : ConLecheX86.Prove.F1.Decl.hintCode h ≤ 2 := by
      cases h <;> simp [ConLecheX86.Prove.F1.Decl.hintCode]
    have hb : InstallW.hintB rw = ConLecheX86.Prove.F1.Decl.hintCode h := by
      unfold InstallW.hintB; rw [h0]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (2 + 256 * InstallW.hintB rw) % 256 = 2
      omega
    · show (2 + 256 * InstallW.hintB rw) / 256 % 256 = hintCode h
      rw [hb, ← hintCode_eq]; omega
    · exact h2
    · intro n hn
      subst hn
      have hb2 : InstallW.hintB rw = 2 := by rw [hb]; rfl
      show (if InstallW.hintB rw = 2 then rw.getD 3 0#64 else 0#64).toNat = n
      simp only [hb2, ite_true]; exact h3
  | axiomDecl _ => simp [declTag] at htag
  | thmDecl _ _ => simp [declTag] at htag
  | opaqueDecl _ _ => simp [declTag] at htag
  | quotDecl _ _ => cases hci
  | indDecl _ _ => cases hci

/-! ## The lps list in BLOCK as u32 cells -/

theorem halves_getD : ∀ (ws : List (BitVec 64)) (m : Nat), m / 2 < ws.length →
    (halves ws).getD m 0#32 = (ws.getD (m / 2) 0#64).extractLsb' (32 * (m % 2)) 32
  | [], m, h => by simp at h
  | w :: ws, 0, _ => rfl
  | w :: ws, 1, _ => rfl
  | w :: ws, m + 2, h => by
    have e : (m + 2) / 2 = m / 2 + 1 := by omega
    simp only [List.length_cons] at h
    rw [e, show (m + 2) % 2 = m % 2 by omega]
    show (halves ws).getD m 0#32 = (ws.getD (m / 2) 0#64).extractLsb' (32 * (m % 2)) 32
    exact halves_getD ws m (by omega)

theorem halves_drop_u32 (bw : List (BitVec 64)) (o m : Nat) (h : o + m / 2 < bw.length) :
    ((halves (bw.drop o)).getD m 0#32).toNat = ConLecheX86.Prove.F1.Decl.u32At bw o m := by
  rw [halves_getD _ m (by rw [List.length_drop]; omega), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem lsOK_of_lpsAt {bw : List (BitVec 64)} {top o : Nat} {lps : List Handle} (hl : LpsAt bw top o lps)
    (htop : top ≤ bw.length) : LsOK (halves (bw.drop o)) lps := by
  obtain ⟨hb, h0, hi⟩ := hl
  unfold ConLecheX86.Prove.F1.Decl.lpsWords at hb
  refine ⟨?_, ?_, fun i hi' => ?_⟩
  · rw [halves_drop_u32 _ _ _ (by omega)]; exact h0
  · rw [Halves.length_halves, List.length_drop]; omega
  · rw [halves_drop_u32 _ _ _ (by omega)]; exact hi i hi'

/-! ## The ghost values and the contract -/

namespace IVArgs

end IVArgs

def declRest (S : BitVec 64) (d : DeclImg) (k : Nat) : SepProp :=
  ((S + 1080#64) ↦₆₄ d.db) ∗ ((S + 1088#64) ↦₆₄ BitVec.ofNat 64 d.n) ∗ ((S + 1096#64) ↦₆₄ BitVec.ofNat 64 d.cap) ∗
    ((S + 1120#64) ↦₆₄ BitVec.ofNat 64 d.top) ∗ ((S + 1128#64) ↦₆₄ BitVec.ofNat 64 d.bcap) ∗
    (d.db ↦₆₄* d.dw.take (4 * k)) ∗ ((d.db + BitVec.ofNat 64 (8 * (4 * k + 4))) ↦₆₄* d.dw.drop (4 * k + 4))

variable [XHost]

/-! ## The cells -/

omit [XHost] in
theorem dw_split (db : BitVec 64) (dw : List (BitVec 64)) (k : Nat) (h : 4 * k + 4 ≤ dw.length) :
    (db ↦₆₄* dw) = (db ↦₆₄* dw.take (4 * k)) ∗ ((db + BitVec.ofNat 64 (32 * k)) ↦₆₄* (dw.drop (4 * k)).take 4) ∗
      ((db + BitVec.ofNat 64 (8 * (4 * k + 4))) ↦₆₄* dw.drop (4 * k + 4)) := by
  rw [eb_split db dw (4 * k) (by omega),
    eb_split (db + BitVec.ofNat 64 (8 * (4 * k))) (dw.drop (4 * k)) 4 (by rw [List.length_drop]; omega), lim_eq,
    List.drop_drop, show (BitVec.ofNat 64 (8 * (4 * k)) : BitVec 64) = BitVec.ofNat 64 (32 * k) by congr 1; omega]

/-! ## The contract is met -/

omit [XHost] in
theorem kAx_lt (rw : List (BitVec 64)) : InstallW.kAx.c0 rw < 2 ^ 32 ∧ InstallW.kAx.val rw < 2 ^ 32 := by
  show (1 : Nat) < 2 ^ 32 ∧ (0 : Nat) < 2 ^ 32
  decide

omit [XHost] in
theorem kThm_lt (rw : List (BitVec 64)) : InstallW.kThm.c0 rw < 2 ^ 32 ∧ InstallW.kThm.val rw < 2 ^ 32 := by
  show (3 : Nat) < 2 ^ 32 ∧ (0 : Nat) < 2 ^ 32
  decide

omit [XHost] in
theorem kDefn_lt (rw : List (BitVec 64)) : InstallW.kDefn.c0 rw < 2 ^ 32 ∧ InstallW.kDefn.val rw < 2 ^ 32 := by
  refine ⟨?_, ?_⟩
  · show 2 + 256 * InstallW.hintB rw < 2 ^ 32
    unfold InstallW.hintB; omega
  · show (rw.getD 2 0#64).toNat / 2 ^ 32 < 2 ^ 32
    have := (rw.getD 2 0#64).isLt
    omega

/-! ## The four wrappers -/

end ConLecheX86.Prove.Env.InstallV
