import ConLecheX86.F2.Compose.HostPartText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Entries
open ConLecheX86.Model (Store Node)
open ConLecheX86.Prove.Store (KeptByte Retie StoreImgOK2)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT
open ConLecheX86.F2.Entries.BridgeProof (union_phys_left union_phys_right_of)
open ConLecheX86.F2.Compose.PinsM
open ConLecheX86.Prove.F9.Top (FrontGhost)

namespace ConLecheX86.F2.Compose.HostT2

/-- **What the first fold may write** at the witness `q`: no byte of DECL, BLOCK, ORDER, the names' handles; of the arena what stands from the floor `fl` on, and below it the bytes of the older nodes that are no key. -/
def firstQ [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) (fl : Nat) (old : Store) (n : Nat) : Prop :=
  ¬ InList q.d.db (8 * q.d.dw.length) (BitVec.ofNat 64 n) ∧ ¬ InList q.d.bb (8 * q.d.bw.length) (BitVec.ofNat 64 n) ∧ ¬ InList q.ob (4 * q.os.length) (BitVec.ofNat 64 n) ∧
    ¬ InList (Wof a + 8192#64) (4 * (viewImg a q.g0).hs.length) (BitVec.ofNat 64 n) ∧
    (InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * fl) (BitVec.ofNat 64 n) → KeptByte (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) old (BitVec.ofNat 64 n))

/-- **The permission of the first fold**: what it may write, inside the work region. So what lies outside the region is not written either. -/
def firstW [XHost] (a : CallArgs) (q : FrontGhost (MMi a).I) (fl : Nat) (old : Store) (n : Nat) : Prop := firstQ a q fl old n ∧ ConLecheX86.Check.V2.InBlock a.work a.wlen n

section First
variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs}

/-- **What the front's output says of the arena**: the image stands for the state's store, and no byte of the arena is one of DECL, BLOCK, ORDER or the names' handles. -/
theorem frontAtQ_img {X1 : XHost} {r : BitVec 64} {q : FrontGhost (@MMi X1 a).I} {h : Heap} {E1 : FrontGhost (@MMi X1 a).I → Prop}
    (hF : (@FrontAtQ X1 (@MMi X1 a).I E1 a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r q).holds h) :
    StoreImgOK2 (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img ∧ ∀ x, InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x →
      ¬ InList q.d.db (8 * q.d.dw.length) x ∧ ¬ InList q.d.bb (8 * q.d.bw.length) x ∧ ¬ InList q.ob (4 * q.os.length) x ∧ ¬ InList (Wof a + 8192#64) (4 * (@viewImg X1 a q.g0).hs.length) x := by
  obtain ⟨h1, h2, hd, rfl, -, hC⟩ := hF
  obtain ⟨h3, h4, hd2, rfl, ⟨h5, h6, hd3, rfl, ⟨h7, h8, hd4, rfl, hDecl, hV⟩, hOrd⟩, -⟩ := hC
  have hc1 : CoversAt (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d) q.d.db fun j => j < 8 * q.d.dw.length := by
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_left (coversAt_words64_base _ _)))))))
  have hc2 : CoversAt (ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) q.d) q.d.bb fun j => j < 8 * q.d.bw.length := by
    unfold ConLecheX86.Prove.F1.Decl.DeclCells
    exact coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right
      (coversAt_sep_right (coversAt_sep_right (coversAt_sep_right (coversAt_words64_base _ _)))))))
  obtain ⟨t1, t2, td, rfl, -, hR⟩ := hV
  have hR' : (@ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW X1 _ (@OutAt X1 a) (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0).holds t2 := hR
  unfold ConLecheX86.F2.Prove.F9.IfaceWholeM.VRW ConLecheX86.F2.Prove.F9.IfaceWholeM.RestW at hR'
  obtain ⟨s1, s2, sd1, rfl, hSt, s3, s4, sd2, rfl, -, s5, s6, sd3, rfl, -, s7, s8, sd4, rfl, hHs,
    s9, s10, sd5, rfl, -, s11, s12, sd6, rfl, -, s13, s14, sd7, rfl, -, rfl, hPure⟩ := hR'
  refine ⟨hPure.1.1, fun x hx => ?_⟩
  have hA : CoversAt (ConLecheX86.Prove.Store.StoreCells2 (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (Wof a) (@viewImg X1 a q.g0).img) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (fun j => j < 4 * (@viewImg X1 a q.g0).img.us.length) := by
    unfold ConLecheX86.Prove.Store.StoreCells2
    exact coversAt_sep_left (coversAt_words32_base _ _)
  obtain ⟨j, hj, e⟩ := hx
  obtain ⟨b, hb⟩ := hA s1 hSt j hj
  rw [← e] at hb
  have h2c := union_phys_right_of td (union_phys_left (h₂ := _) hb)
  refine ⟨not_inList hd4 hDecl hc1 h2c, not_inList hd4 hDecl hc2 h2c, not_inList_right hd3 hOrd (coversAt_orderCells (Wof a) q.ob q.os) (union_phys_right_of hd4 h2c), ?_⟩
  rintro ⟨i, hi, e'⟩
  obtain ⟨b', hb'⟩ := coversAt_store_words32_base (Wof a + 8192#64) (@viewImg X1 a q.g0).hs s7 hHs i hi
  rw [← e'] at hb'
  exact not_both_left sd1 hb (union_phys_right_of sd2 (union_phys_right_of sd3 (union_phys_left hb')))

/-- **The front's output at `q` goes over to the first fold's host.** -/
theorem frontAtQ_first {X1 : XHost} (hX1 : FoldHostOK X1 code ro k0 k1 a) (hok : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a) (hS : ConLecheX86.Check.SliceOk a.work a.wlen) {r : BitVec 64}
    {q : FrontGhost (@MMi X1 a).I} {h : Heap} {fl : Nat} {old : Store} {E1 : FrontGhost (@MMi X1 a).I → Prop} {E2 : FrontGhost (@MMi (X1.narrow (@firstW X1 a q fl old)) a).I → Prop}
    (hE1 : E1 q → @ERec2 X1 a q.g0)
    (hP : E1 q → Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (@viewImg X1 a q.g0).img.us.length (@viewImg X1 a q.g0).hs.length)
    (hE2 : E1 q → E2 ⟨q.σ0, rmap X1 (X1.narrow (@firstW X1 a q fl old)) a q.g0 fl old, q.rs, q.d, q.ob, q.os⟩)
    (hF : (@FrontAtQ X1 (@MMi X1 a).I E1 a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r q).holds h)
    (hs : ∀ x c, h.phys x = some c → RegionCell code ro k0 k1 a x c) (hr : Retie (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img fl old) :
    (@FrontAtQ (X1.narrow (@firstW X1 a q fl old)) (@MMi (X1.narrow (@firstW X1 a q fl old)) a).I E2 a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) r
      ⟨q.σ0, rmap X1 (X1.narrow (@firstW X1 a q fl old)) a q.g0 fl old, q.rs, q.d, q.ob, q.os⟩).holds h := by
  obtain ⟨hI, hA⟩ := frontAtQ_img hF
  have hE : E1 q := by obtain ⟨h1, h2, -, -, ⟨-, -, hE⟩, -⟩ := hF; exact hE
  have hacc : @ConLecheX86.Prove.F9.Decl.AccD (@MMi X1 a).I X1 (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.d := by
    obtain ⟨h1, h2, -, -, ⟨-, ⟨-, -, -, -, -, -, hacc, -⟩, -⟩, -⟩ := hF; exact hacc
  have hc : (@viewImg X1 a q.g0).img.us.length ≤ 2 ^ 32 := by rw [hI.arena.len]; exact hI.wf2.cap_le
  have hback : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  have hQ : ∀ x : BitVec 64, ¬ InList q.d.db (8 * q.d.dw.length) x → ¬ InList q.d.bb (8 * q.d.bw.length) x →
      ¬ InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x →
      ¬ InList (Wof a + 8192#64) (4 * (@viewImg X1 a q.g0).hs.length) x → ¬ InList q.ob (4 * q.os.length) x → @firstQ X1 a q fl old x.toNat := fun x h1 h2 h3 h4 h5 => by
    unfold firstQ
    rw [hback]
    have hl : fl ≤ (@viewImg X1 a q.g0).img.us.length := Nat.le_trans hr.floor (by rw [hI.top, hI.arena.len]; exact hI.wf2.top_le)
    exact ⟨h1, h2, h5, h4, fun ⟨j, hj, e⟩ => absurd ⟨j, by omega, e⟩ h3⟩
  have hfr := freeQ_placed hok hS (hP hE) hQ
  have hQf : ∀ j, 4 * fl ≤ j → j < 4 * (@viewImg X1 a q.g0).img.us.length → @firstQ X1 a q fl old (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a + BitVec.ofNat 64 j).toNat := fun j h1 h2 => by
    unfold firstQ
    rw [hback]
    obtain ⟨n1, n2, n3, n4⟩ := hA _ ⟨j, h2, rfl⟩
    refine ⟨n1, n2, n3, n4, fun ⟨i, hi, e⟩ => ?_⟩
    have e2 := congrArg BitVec.toNat (BitVec.add_right_inj (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) |>.mp e)
    simp only [BitVec.toNat_ofNat] at e2
    omega
  have hQk : ∀ x, KeptByte (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) old x → @firstQ X1 a q fl old x.toNat := fun x hx => by
    unfold firstQ
    rw [hback]
    have hin : InList (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (@viewImg X1 a q.g0).img.us.length) x := by
      obtain ⟨g, v, hv, p, hp, j, hj, e⟩ := hx
      have h1 := @ConLecheX86.Prove.Store.keptOf_units X1 v p hp
      have h2 := hr.inside g v hv
      exact ⟨_, by omega, e⟩
    obtain ⟨n1, n2, n3, n4⟩ := hA x hin
    exact ⟨n1, n2, n3, n4, fun _ => hx⟩
  have hX2 : FoldHostQ (X1.narrow (@firstW X1 a q fl old)) (@firstQ X1 a q fl old) code ro k0 k1 a :=
    ⟨hX1.1, hX1.2.1, hX1.2.2.1, fun x hx hq => by obtain ⟨i, hi, e⟩ := id hx; exact ⟨by rw [e]; exact hX1.2.2.2.1 i hi, hq, hx⟩, hX1.2.2.2.2⟩
  have hD : @ConLecheX86.Prove.F9.Decl.AccD (@MMi (X1.narrow (@firstW X1 a q fl old)) a).I (X1.narrow (@firstW X1 a q fl old)) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.d := by
    have h1 := acc_part X1 _ hX2 hfr hok hacc.1
    have h2 : @WrOK (X1.narrow (@firstW X1 a q fl old)) (Wof a) 4096 := (show @ConLecheX86.Prove.F9.IfaceWholeM.AccW (X1.narrow (@firstW X1 a q fl old)) (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M.toLMap (Wof a) _ from h1).1.2.1
    exact ⟨h1, h2, hacc.2.2.1, hacc.2.2.2⟩
  exact frontAtQ_part X1 _ hX1 hX2 hfr hok hE1 hE2 hF hs hQ hD hr hQf hQk

end First

end ConLecheX86.F2.Compose.HostT2
