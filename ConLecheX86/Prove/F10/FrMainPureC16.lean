import ConLecheX86.Prove.F10.FrMainCC16
import ConLecheX86.M1.LinkHC
import ConLecheX86.M5.LinkEntries
import ConLecheX86.M5.PrepLink

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Prep
open ConLecheX86.Model.Builtin hiding namesH
open ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.F1.Lines
open ConLecheX86.Prove.F10.BiInit (NameW2)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom)
open ConLecheX86.Prove.F10.Prep (nflag KeyFlags)
open ConLecheX86.Prove.F1 (bytesU)

namespace ConLecheX86.Prove.F10.FrMainC16
open ConLecheX86.Prove.F10.FrMain (b0 b1 b1f b2 b3 code code_eq_text)

/-- The name handle DECL record `k`'s `w1` names (its low half). -/
def w1name (d : DeclImg) (k : Nat) : Nat := (d.dw.getD (4 * k + 1) 0#64).toNat % 2 ^ 32

/-- Every record of a parse state decodes on its store. -/
def AllDecD (p : PState) : Prop := ∀ r ∈ p.decls.toList, (p.st.decD r).isSome

/-! ## Helpers -/

/-- Every element of a list whose `mapM` succeeds is mapped to a value. -/
theorem fm_isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {L : List β}, l.mapM f = some L → ∀ a ∈ l, (f a).isSome
  | [], _, _, a, ha => by simp at ha
  | b :: l, L, h, a, ha => by
    obtain ⟨c, L', hc, hl, -⟩ := ConLecheX86.Link.Prep.mapM_cons_some.1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hc]; rfl
    · exact fm_isSome_of_mapM hl a ha

/-- The names of a decoding record decode. -/
theorem fm_names_dec {st : Store} {d : DeclH} (hd : (st.decD d).isSome) :
    ∀ n ∈ Prep.namesH d, (st.decodeN n).isSome := by
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hd
  exact fm_isSome_of_mapM (ConLecheX86.Link.Prep.namesH_dec hD)

/-- A decoding name handle is a name node. -/
theorem fm_node_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hd
  cases hnode : st.node? h with
  | none => unfold Store.decodeN at hn; simp only [Store.viewN?, hnode] at hn; cases hn
  | some nd =>
    cases nd with
    | n v => exact ⟨v, rfl⟩
    | _ => unfold Store.decodeN at hn; simp only [Store.viewN?, hnode] at hn; cases hn

/-- The key of a `KeyOK` record is its DECL `w1` low half. -/
theorem fm_keyH_w1 {dw ws : List (BitVec 64)} {top k : Nat} {r : DeclH} (hr : RecAt dw ws top k r) (hkey : KeyOK r) :
    keyH r = some ((dw.getD (4 * k + 1) 0#64).toNat % 2 ^ 32) := by
  unfold RecAt at hr
  cases r with
  | axiomDecl cv => simp only [keyH, Prep.namesH, List.head?_cons]; rw [hr.2.1.1]
  | defnDecl cv v h => simp only [keyH, Prep.namesH, List.head?_cons]; rw [hr.2.1.1]
  | thmDecl cv v => simp only [keyH, Prep.namesH, List.head?_cons]; rw [hr.2.1.1]
  | opaqueDecl cv v => simp only [keyH, Prep.namesH, List.head?_cons]; rw [hr.2.1.1]
  | quotDecl q cv => simp only [keyH, Prep.namesH, List.head?_cons]; rw [hr.2.1.1]
  | indDecl block nP =>
    simp only [KeyOK] at hkey
    obtain ⟨-, -, -, hm⟩ := hr
    match hb : block, hkey, hm with
    | .indInfo cv fl :: rest, _, hm =>
      simp only [firstType] at hm
      simp only [keyH, Prep.namesH, List.map_cons, List.head?_cons]
      rw [hm.1]; rfl

theorem fm_mem_of_keyH {r : DeclH} {n : Handle} (h : keyH r = some n) : n ∈ Prep.namesH r := by
  unfold keyH at h
  cases hn : Prep.namesH r with
  | nil => rw [hn] at h; cases h
  | cons a l => rw [hn] at h; simp only [List.head?_cons, Option.some.injEq] at h; subst h; exact List.mem_cons_self

/-- The well-known name of key number `j` (1..5; no name has the number 6). -/
def fmKeyWk : Nat → WkN
  | 1 => .eqName
  | 2 => .natName
  | 3 => .emptyName
  | 4 => .falseName
  | _ => .boolName

/-- **The six key numbers name one well-known name each** (a finite check). -/
theorem fm_wk_key : ∀ k ∈ WkN.all, 1 ≤ (wkFlag k).toNat % 32 → (wkFlag k).toNat % 32 ≤ 6 →
    k = fmKeyWk ((wkFlag k).toNat % 32) := by
  decide +kernel

theorem fm_flagOf_key {N : Name} (h1 : 1 ≤ (ConLecheX86.Link.flagOf N).toNat % 32)
    (h6 : (ConLecheX86.Link.flagOf N).toNat % 32 ≤ 6) :
    N = (fmKeyWk ((ConLecheX86.Link.flagOf N).toNat % 32)).name := by
  unfold ConLecheX86.Link.flagOf at h1 h6 ⊢
  cases hf : WkN.all.find? (fun k => k.name == N) with
  | none => rw [hf] at h1; simp at h1
  | some k =>
    rw [hf] at h1 h6
    dsimp only at h1 h6 ⊢
    have hk := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    rw [← fm_wk_key k hk h1 h6]
    exact (beq_iff_eq.1 hp).symm

/-- Two names with the same key number 1..6 are equal. -/
theorem fm_flag_unique {N1 N2 : Name}
    (he : (ConLecheX86.Link.flagOf N1).toNat % 32 = (ConLecheX86.Link.flagOf N2).toNat % 32)
    (h1 : 1 ≤ (ConLecheX86.Link.flagOf N1).toNat % 32) (h6 : (ConLecheX86.Link.flagOf N1).toNat % 32 ≤ 6) :
    N1 = N2 := by
  rw [fm_flagOf_key h1 h6, fm_flagOf_key (N := N2) (he ▸ h1) (he ▸ h6), he]

/-- `keysH` of records that all have a key. -/
theorem fm_keysH_ok : ∀ {l : List DeclH}, (∀ r ∈ l, (keyH r).isSome) →
    keysH l = .ok (l.map fun r => (keyH r).getD 0)
  | [], _ => rfl
  | r :: l, h => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h r List.mem_cons_self)
    have ih := fm_keysH_ok (l := l) (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    simp only [keysH] at ih ⊢
    simp only [List.mapM_cons, hk, ih]
    rw [List.map_cons, hk, Option.getD_some]
    rfl

/-! ## The facts -/

end ConLecheX86.Prove.F10.FrMainC16
