import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtGiveBack238

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- **The records above the target major, given back.** Eight of the nine pieces: the junk below the `fvs`
list, the two lists, the ihs array (its `l` written cells and its `nF - l` unwritten ones) and the junk
between and above them. The ninth, the target major, is glued on in `roomRecs_memRegion`, where the `if` of
`TmHeld` is taken apart. -/
theorem roomTail_memRegion {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} {l : Nat} {ihs : List Handle} {rt : BitVec 64}
    (haddr : Addrs T a p rt) (hihs : ihs.length = l) (hl : 4 * l ≤ 4 * a.a.x.nF)
    (hrt : rt.toNat ≤ a.rl.toNat) :
    (memRegion (tmTop T a) (p.fvsA.toNat - (tmTop T a).toNat) ∗
      (IbList p.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs) ∗
        (memRegion (p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length))
            (p.wsA.toNat - (p.fvsA.toNat + 4 * p.fvs.length)) ∗
          (IbList p.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws) ∗
            (memRegion (p.wsA + BitVec.ofNat 64 (4 * p.ws.length))
                (p.ihsA.toNat - (p.wsA.toNat + 4 * p.ws.length)) ∗
              (IbList p.ihsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs) ∗
                (memRegion (p.ihsA + BitVec.ofNat 64 (4 * l)) (4 * a.a.x.nF - 4 * l) ∗
                  memRegion (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF))
                    (rt.toNat - (p.ihsA.toNat + 4 * a.a.x.nF))))))))) ⊢
      memRegion (tmTop T a) (rt.toNat - (tmTop T a).toNat) := by
  have hrl := a.rl.isLt
  have c1 := haddr.fvs1
  have c2 := haddr.fvs2
  have c3 := haddr.ws2
  have c4 := haddr.ihs2
  have h3 : (p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)).toNat = p.fvsA.toNat + 4 * p.fvs.length :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have h5 : (p.wsA + BitVec.ofNat 64 (4 * p.ws.length)).toNat = p.wsA.toNat + 4 * p.ws.length :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have h7 : (p.ihsA + BitVec.ofNat 64 (4 * l)).toNat = p.ihsA.toNat + 4 * l :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have h8 : (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat = p.ihsA.toNat + 4 * a.a.x.nF :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
  have hlf : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs).length = p.fvs.length := List.length_map ..
  have hlw : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws).length = p.ws.length := List.length_map ..
  have hli : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs).length = ihs.length := List.length_map ..
  have e1 : IbList p.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs) ⊢
      memRegion p.fvsA ((p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)).toNat - p.fvsA.toNat) := by
    rw [h3, show p.fvsA.toNat + 4 * p.fvs.length - p.fvsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.fvs).length from by
      rw [hlf]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [hlf]; omega)
  have e2 : IbList p.wsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws) ⊢
      memRegion p.wsA ((p.wsA + BitVec.ofNat 64 (4 * p.ws.length)).toNat - p.wsA.toNat) := by
    rw [h5, show p.wsA.toNat + 4 * p.ws.length - p.wsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s p.ws).length from by
      rw [hlw]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [hlw]; omega)
  have e3 : IbList p.ihsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs) ⊢
      memRegion p.ihsA ((p.ihsA + BitVec.ofNat 64 (4 * l)).toNat - p.ihsA.toNat) := by
    rw [h7, show p.ihsA.toNat + 4 * l - p.ihsA.toNat = 4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s ihs).length from by
      rw [hli, hihs]; omega]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [hli, hihs]; omega)
  rw [show p.wsA.toNat - (p.fvsA.toNat + 4 * p.fvs.length)
        = p.wsA.toNat - (p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)).toNat from by rw [h3],
    show p.ihsA.toNat - (p.wsA.toNat + 4 * p.ws.length)
        = p.ihsA.toNat - (p.wsA + BitVec.ofNat 64 (4 * p.ws.length)).toNat from by rw [h5],
    show rt.toNat - (p.ihsA.toNat + 4 * a.a.x.nF)
        = rt.toNat - (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat from by rw [h8],
    show 4 * a.a.x.nF - 4 * l
        = (p.ihsA + BitVec.ofNat 64 (4 * a.a.x.nF)).toNat
          - (p.ihsA + BitVec.ofNat 64 (4 * l)).toNat from by rw [h7, h8]; omega]
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono e1 (sepConj_mono (Entails.refl _)
    (sepConj_mono e2 (sepConj_mono (Entails.refl _) (sepConj_mono e3 (Entails.refl _))))))) ?_
  rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.ihsA + BitVec.ofNat 64 (4 * l)) (by rw [h7, h8]; omega) (by rw [h8]; omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.ihsA) (by rw [h7]; omega) (by omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.wsA + BitVec.ofNat 64 (4 * p.ws.length)) (by rw [h5]; omega) (by omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.wsA) (by rw [h5]; omega) (by omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.fvsA + BitVec.ofNat 64 (4 * p.fvs.length)) (by rw [h3]; omega) (by omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := p.fvsA) (by rw [h3]; omega) (by omega),
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := tmTop T a) (by omega) (by omega)]
  exact Entails.refl _

/-- **Everything the function made in the room, as the bytes from the room's old top to its current top.**
The target major is 64 bytes at `a.rt` when `ib_tmaj_at` answered out of range and nothing at all in range;
`TmAt` is what says which, and in range it also says that the room's old top IS the junk's base. -/
theorem roomRecs_memRegion {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} {l : Nat} {ihs : List Handle} {rt : BitVec 64}
    (htm : TmAt T a p) (haddr : Addrs T a p rt) (hihs : ihs.length = l)
    (hl : 4 * l ≤ 4 * a.a.x.nF) (hrt : rt.toNat ≤ a.rl.toNat) :
    RoomRecs T a p l ihs rt ⊢ memRegion a.rt (rt.toNat - a.rt.toNat) := by
  have hrl := a.rl.isLt
  have c1 := haddr.fvs1
  have c2 := haddr.fvs2
  have c3 := haddr.ws2
  have c4 := haddr.ihs2
  have htail := roomTail_memRegion T haddr hihs hl hrt
  unfold RoomRecs TmHeld
  unfold TmAt at htm
  by_cases hc : a.a.c < a.a.g.cls.length
  ·
    have hTop : tmTop T a = a.rt := by unfold tmTop; rw [if_pos hc]
    rw [hTop] at htail
    rw [if_pos hc, emp_sepConj, hTop]
    exact htail
  ·
    rw [if_neg hc] at htm
    obtain ⟨hci, hfits, -⟩ := htm
    have hfv := p.fvsA.isLt
    have hTop : tmTop T a = a.rt + 64#64 := by unfold tmTop; rw [if_neg hc]
    have hadd : (a.rt + 64#64).toNat = a.rt.toNat + 64 := ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)
    have hlen8 : (P1.tmDefaultWords p.ci.ind p.ci.lvls).length = 8 := rfl
    have hTm : (p.ciA ↦₆₄* P1.tmDefaultWords p.ci.ind p.ci.lvls) ⊢
        memRegion a.rt ((tmTop T a).toNat - a.rt.toNat) := by
      have hw := ConLecheX86.Prove.F11.G4.Part144.MinorTy.words64_memRegion (P1.tmDefaultWords p.ci.ind p.ci.lvls) a.rt (by rw [hlen8]; omega)
      rw [hlen8] at hw
      rw [hci, hTop, hadd, show a.rt.toNat + 64 - a.rt.toNat = 8 * 8 from by omega]
      exact hw
    rw [if_neg hc]
    refine Entails.trans (sepConj_mono hTm htail) ?_
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := a.rt) (mid := tmTop T a) (hi := rt) (by rw [hTop, hadd]; omega) (by omega)]
    exact Entails.refl _

/-! ## Lending the hypothesis parts' argument array to `mk_app_n` -/

/-! ## Giving the room back at the loop cut (the recursive path) -/

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
