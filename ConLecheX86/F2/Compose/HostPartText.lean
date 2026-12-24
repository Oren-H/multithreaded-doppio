import ConLecheX86.F2.Entries.FrontAt
import ConLecheX86.F2.Compose.HostT2Text
import ConLecheX86.F2.Compose.HostPartPlaces

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Entries.BridgeProof (union_phys_left union_phys_right_of)
open ConLecheX86.F2.Compose.PinsM
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)

namespace ConLecheX86.F2.Compose.HostT2

/-- The same with a fact about the layout alone. -/
abbrev FrontAt [XHost] (I : ConLecheX86.Prove.F9.Decl.Iface) (E : I.G → Prop) (b pb : ByteArray) (S B lo r : BitVec 64) (q : FrontGhost I) : SepProp :=
  FrontAtQ I (fun q => E q.g0) b pb S B lo r q

/-- The store of a state of the junction. -/
noncomputable def stOf [XHost] (a : CallArgs) (σ : (MMi a).I.P.St) : ConLecheX86.Model.Store := ConLecheX86.F2.Prove.F9.IfaceWhole.St.rs (L2 := L2At a) σ |>.store

section Part
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {Q : Nat → Prop}

/-- **The front's output at `q` goes over to a host that writes the part `Q`.** -/
theorem frontAtQ_part (X1 X2 : XHost) (hX1 : FoldHostOK X1 code ro k0 k1 a) (hX2 : FoldHostQ X2 Q code ro k0 k1 a) (hfr : FreeQ a Q)
    (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) {r : BitVec 64} {q : FrontGhost (@MMi X1 a).I} {h : Heap} {fl : Nat} {old : ConLecheX86.Model.Store}
    {E1 : FrontGhost (@MMi X1 a).I → Prop} {E2 : FrontGhost (@MMi X2 a).I → Prop} (hE1 : E1 q → @ERec2 X1 a q.g0)
    (hE2 : E1 q → E2 ⟨q.σ0, rmap X1 X2 a q.g0 fl old, q.rs, q.d, q.ob, q.os⟩)
    (hF : (@FrontAtQ X1 (@MMi X1 a).I E1 a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r q).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c)
    (hQ : ∀ x : BitVec 64, ¬ InList q.d.db (8 * q.d.dw.length) x → ¬ InList q.d.bb (8 * q.d.bw.length) x →
      ¬ InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x →
      ¬ InList (Wof a + 8192#64) (4 * (@viewImg X1 a q.g0).hs.length) x → ¬ InList q.ob (4 * q.os.length) x → Q x.toNat)
    (hAccD : @ConLecheX86.Prove.F9.Decl.AccD (@MMi X2 a).I X2 (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.d)
    (hr : ConLecheX86.Prove.Store.Retie (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img fl old)
    (hQf : ∀ j, 4 * fl ≤ j → j < 4 * (@viewImg X1 a q.g0).img.us.length → Q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a + BitVec.ofNat 64 j).toNat)
    (hQk : ∀ x, ConLecheX86.Prove.Store.KeptByte (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) old x → Q x.toNat) :
    (@FrontAtQ X2 (@MMi X2 a).I E2 a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r
      ⟨q.σ0, rmap X1 X2 a q.g0 fl old, q.rs, q.d, q.ob, q.os⟩).holds h := by
  obtain ⟨h1, h2, hd, rfl, ⟨rfl, ⟨hfr0, hsh, hlen, hrv, hlv, hlo, hacc, hrd⟩, hE⟩, hC⟩ := hF
  obtain ⟨h3, h4, hd2, rfl, ⟨h5, h6, hd3, rfl, ⟨h7, h8, hd4, rfl, hDecl, hV⟩, hOrd⟩, hMem⟩ := hC
  have hs3 := supp_union_left (supp_union_right hd hs)
  have hs8 := supp_union_right hd4 (supp_union_left hs3)
  have hs6 := supp_union_right hd3 hs3
  have hc1 : CoversAt (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d) q.d.db fun j => j < 8 * q.d.dw.length := by
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_left (coversAt_words64_base _ _)))))))
  have hc2 : CoversAt (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d) q.d.bb fun j => j < 8 * q.d.bw.length := by
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_words64_base _ _)))))))
  have hq8 : ∀ x c, h8.phys x = some c → Q x.toNat ∨ InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x ∨ InList (Wof a + 8192#64) (4 * (@viewImg X1 a q.g0).hs.length) x := fun x c hx => by
    by_cases h : InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x
    · exact Or.inr (Or.inl h)
    by_cases h' : InList (Wof a + 8192#64) (4 * (@viewImg X1 a q.g0).hs.length) x
    · exact Or.inr (Or.inr h')
    exact Or.inl (hQ x (not_inList hd4 hDecl hc1 hx) (not_inList hd4 hDecl hc2 hx) h h' (not_inList_right hd3 hOrd (coversAt_orderCells (Wof a) q.ob q.os) (union_phys_right_of hd4 hx)))
  have hV2 := vw_transfer X1 X2 hX1 hX2 hfr hok (g := q.g0) (hE1 hE).2 hacc.1 hV hs8 hq8 hr hQf hQk
  exact ⟨_, _, hd, rfl, ⟨rfl, ⟨hfr0, hsh, hlen, hrv, hlv, hlo, hAccD, rdOK_of_coversAtQ hX2 hOrd hs6 (coversAt_orderCells (Wof a) q.ob q.os)⟩, hE2 hE⟩, _, _, hd2, rfl,
    ⟨_, _, hd3, rfl, ⟨_, _, hd4, rfl, hDecl, hV2⟩, hOrd⟩, hMem⟩

end Part

end ConLecheX86.F2.Compose.HostT2
