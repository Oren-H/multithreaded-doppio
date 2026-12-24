import ConLecheX86.F2.Store.FvrFacts2
import ConLecheX86.F2.Prove.Walk.GoMBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Walk.GoM (binNode)
open_if_ns ConLecheX86.Prove.Walk.GoM

namespace ConLecheX86.F2.Prove.Walk

/-- The node `h` has class below 15, and the reservation `dd` holds 48 bytes for each class and `m` more; so does the stack pointer `r`. -/
def ClassRoom (m dd r : Nat) (us : List (BitVec 32)) (h : Nat) : Prop := cls us h < 15 ∧ 48 * cls us h + m ≤ dd ∧ 48 * cls us h + m ≤ r

/-- The code's test of the class, taken: the header's second byte is below 240. -/
theorem cls_of_byte {us : List (BitVec 32)} {h : Nat} (hh : (BitVec.setWidth 8 (us.getD h 0#32 >>> 8)).ult 240#8 = true) : cls us h < 15 := by
  rw [cls_unit]
  show (us.getD h 0#32).toNat / 4096 % 16 < 15
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hh
  have : (240#8).toNat = 240 := rfl
  omega

/-- The room of every class below 15. -/
def classRoom (m : Nat) : Nat := 672 + m

theorem ClassRoom.of_entry {m dd r : Nat} {us : List (BitVec 32)} {h : Nat} (hc : cls us h < 15) (hd : classRoom m ≤ dd) (hs : classRoom m ≤ r) :
    ClassRoom m dd r us h := by unfold classRoom at hd hs; exact ⟨hc, by omega, by omega⟩

/-- The same node under another name of its number. -/
theorem ClassRoom.at {m dd r : Nat} {us : List (BitVec 32)} {h n : Nat} (hr : ClassRoom m dd r us h) (e : n = h) : ClassRoom m dd r us n := e ▸ hr

/-- The class of a node made before is the same in a grown image. -/
theorem cls_grow {img img' : StoreImg2} (hg : Grow2 img img') {c : Nat} (hc : c < img.top) : cls img'.us c = cls img.us c := by
  rw [cls_unit, cls_unit]
  exact congrArg (fun w : BitVec 32 => w.toNat / 4096 % 16) (hg.old c hc)

/-- **The way down**: a child that is an expression has its room at a reservation at most 48 smaller, in every grown image. -/
theorem ClassRoom.kid {m dd dd' r r' : Nat} {st : Store} {img img' : StoreImg2} {h c : Nat} {v : NodeE} (hr : ClassRoom m dd r img.us h)
    (hok : StoreImgOK2 st img) (hg : Grow2 img img') (hv : st.viewE? h = some v) (hc : ¬ FvrKids (fun k => k ≠ c) (.e v))
    (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us c := by
  obtain ⟨ent, hent, hentv⟩ := node?_eq_some (node?_of_viewE hv)
  have hstep := hok.arena.cls_step hok.wf ⟨ent, hent, by rw [hentv]; exact hc⟩ hr.1
  have hlt : c < h := Classical.byContradiction fun hn => hc (by
    rw [← hentv]; exact (fvrKids_of_node hok.wf hent).mono (Q := fun k => k ≠ c) fun k hk hkc => hn (by rw [← hkc]; exact hk.1))
  have htop : c < img.top := by
    rw [hok.top]
    exact Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_add_right _ _) (hok.wf2.span h ent hent).2)
  unfold ClassRoom
  rw [cls_grow hg htop]
  have h1 := hr.1
  have h2 := hr.2
  exact ⟨by omega, by omega, by omega⟩

/-- A walk's visit has 48 bytes and `m` more. -/
theorem ClassRoom.floor {m dd r : Nat} {st : Store} {img : StoreImg2} {h : Nat} {E : Expr} (hr : ClassRoom m dd r img.us h)
    (hok : StoreImgOK2 st img) (hd : st.decodeE h = some E) : 48 + m ≤ dd ∧ 48 + m ≤ r := by
  obtain ⟨ent, hent, -⟩ := lt_top_of_decodeE hok.wf (by rw [hd]; rfl)
  obtain ⟨e, he⟩ := node_e_of_decodeE hent (by rw [hd]; rfl)
  have h1 := hok.arena.fvr h ent hent
  rw [he] at h1
  have h2 : 1 ≤ cls img.us h := h1.cls.pos
  have h3 := hr.2
  exact ⟨by omega, by omega⟩

section Kids
variable {m dd dd' r r' : Nat} {st : Store} {img img' : StoreImg2} {h : Nat} (hr : ClassRoom m dd r img.us h) (hok : StoreImgOK2 st img) (hg : Grow2 img img')
include hr hok hg

theorem ClassRoom.app_f {f a : Nat} (hv : st.viewE? h = some (.app f a)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us f :=
  hr.kid hok hg hv (fun hk => hk.1 rfl) hd hs

theorem ClassRoom.app_a {f a : Nat} (hv : st.viewE? h = some (.app f a)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us a :=
  hr.kid hok hg hv (fun hk => hk.2 rfl) hd hs

theorem ClassRoom.lam_t {t b : Nat} (hv : st.viewE? h = some (.lam t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us t :=
  hr.kid hok hg hv (fun hk => hk.1 rfl) hd hs

theorem ClassRoom.lam_b {t b : Nat} (hv : st.viewE? h = some (.lam t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us b :=
  hr.kid hok hg hv (fun hk => hk.2 rfl) hd hs

theorem ClassRoom.pi_t {t b : Nat} (hv : st.viewE? h = some (.forallE t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us t :=
  hr.kid hok hg hv (fun hk => hk.1 rfl) hd hs

theorem ClassRoom.pi_b {t b : Nat} (hv : st.viewE? h = some (.forallE t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us b :=
  hr.kid hok hg hv (fun hk => hk.2 rfl) hd hs

theorem ClassRoom.bin_t {lam : Bool} {t b : Nat} (hv : st.viewE? h = some (binNode lam t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) :
    ClassRoom m dd' r' img'.us t := by
  cases lam
  · exact hr.pi_t hok hg hv hd hs
  · exact hr.lam_t hok hg hv hd hs

theorem ClassRoom.bin_b {lam : Bool} {t b : Nat} (hv : st.viewE? h = some (binNode lam t b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) :
    ClassRoom m dd' r' img'.us b := by
  cases lam
  · exact hr.pi_b hok hg hv hd hs
  · exact hr.lam_b hok hg hv hd hs

theorem ClassRoom.let_t {t v b : Nat} (hv : st.viewE? h = some (.letE t v b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us t :=
  hr.kid hok hg hv (fun hk => hk.1 rfl) hd hs

theorem ClassRoom.let_v {t v b : Nat} (hv : st.viewE? h = some (.letE t v b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us v :=
  hr.kid hok hg hv (fun hk => hk.2.1 rfl) hd hs

theorem ClassRoom.let_b {t v b : Nat} (hv : st.viewE? h = some (.letE t v b)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us b :=
  hr.kid hok hg hv (fun hk => hk.2.2 rfl) hd hs

theorem ClassRoom.proj_e {s i e : Nat} (hv : st.viewE? h = some (.proj s i e)) (hd : dd ≤ dd' + 48) (hs : r ≤ r' + 48) : ClassRoom m dd' r' img'.us e :=
  hr.kid hok hg hv (fun hk => hk rfl) hd hs

end Kids

end ConLecheX86.F2.Prove.Walk
