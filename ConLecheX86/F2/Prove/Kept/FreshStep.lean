import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Kept.FreshStep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore freshStore_res findV_res)

namespace ConLecheX86.F2.Prove.Kept.Fresh

/-- A decoded name handle has a name node of 6 units or more. -/
private theorem name_units {st : Store} {n : Handle} (hd : (st.decodeN n).isSome = true) :
    ∃ ent, st.nodes[n]? = some ent ∧ 6 ≤ ent.node.units := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? n with
  | none => rw [hv] at hd; simp at hd
  | some v =>
    unfold Store.viewN? Store.node? at hv
    cases he : st.nodes[n]? with
    | none => rw [he] at hv; simp at hv
    | some ent =>
      rw [he] at hv
      refine ⟨ent, rfl, ?_⟩
      simp only [Option.map_some] at hv
      cases hn : ent.node with
      | n v' => cases v' <;> simp [Node.units, Node.small, Node.words]
      | _ => rw [hn] at hv; simp at hv

private theorem nameOK_freshU {st : Store} {V : EnvV} {us us' : List (BitVec 32)} (hn : NameOK st V us)
    (hf : FreshW st us us') (hwf : st.WF2) : NameOK st V us' := by
  intro n hd
  obtain ⟨ent, hent, hw⟩ := name_units hd
  have hkeep : us'.getD (n + 4) 0 = us.getD (n + 4) 0 := by
    rcases hf.2 (n + 4) with h | ⟨hl, -⟩
    · exact h
    · exfalso
      simp only [Store.node?, Option.isSome_map] at hl
      obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp hl
      have := hwf.apart n ent (n + 4) e2 hent he2 (by simp only [Handle]; omega)
      simp only [Handle] at this
      omega
  rw [u64At_low, hkeep, ← u64At_low]
  exact hn n hd

/-- **The arguments of the next call**: after a call at `x.h` that returned
`(st1, img1)`, every argument of `freshC` but the key holds at any key `b` that decodes. -/
theorem fresh_next {x : FArgs} {b : Nat} {st1 : Store} {img1 : StoreImg2}
    (hx : StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.h).isSome ∧ (x.ovl = 0#64 ↔ x.V.ovl = []) ∧
      x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧ (x.V.ovl = [] → NameOK x.st x.V x.img.us) ∧
      x.lo.toNat + 16 ≤ x.lim.toNat)
    (hb : (x.st.decodeE b).isSome)
    (hs : freshStore x.st x.V x.h = some st1 ∧ StoreImgOK2 st1 img1 ∧ FreshWords x.st x.img img1) :
    StoreImgOK2 st1 img1 ∧ (st1.decodeE b).isSome ∧ (x.ovl = 0#64 ↔ x.V.ovl = []) ∧
      x.lit.getLsbD 0 = st1.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = st1.strRes ∧ (x.V.ovl = [] → NameOK st1 x.V img1.us) ∧
      x.lo.toNat + 16 ≤ x.lim.toNat := by
  obtain ⟨hok, -, hovl, hl0, hl1, hname, hlim⟩ := hx
  obtain ⟨hfs, hok1, hfw⟩ := hs
  have heq := freshStore_res hfs
  have hn1 : x.V.ovl = [] → NameOK x.st x.V img1.us := fun hv => nameOK_freshU (hname hv) hfw.2 hok.wf2
  refine ⟨hok1, ?_, hovl, ?_, ?_, ?_, hlim⟩
  · rw [heq, ConLecheX86.Link.decodeE_res]; exact hb
  · rw [heq]; exact hl0
  · rw [heq]; exact hl1
  · intro hv
    rw [heq]
    intro n hd
    rw [ConLecheX86.Link.decodeN_res] at hd
    rw [findV_res]
    exact hn1 hv n hd

end ConLecheX86.F2.Prove.Kept.Fresh
