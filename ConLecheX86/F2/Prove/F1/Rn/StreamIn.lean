import ConLecheX86.F2.Prove.F1.RenumLines
import ConLecheX86.F2.Compose.Supply.StreamWF2
import ConLecheX86.F2.Prove.F10.FrMainPureC16

open Kraken.X64

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum
open ConLecheX86.Link.Renum
open ConLecheX86.Prove.F1 (bytesU)
open ConLecheX86.Prove.F1.Lines (splitLines)
open ConLecheX86.Prove.F1.RenumLines (streamR streamR_records)
open ConLecheX86.F2.Compose.Supply.StreamWF2 (PW applyLineM_pw startM_pw)
open ConLecheX86.F2.Compose.Supply.PartStream (applyLineM_nn0)
open ConLecheX86.F2.Prove.F10.FrMainC16 (InputM StreamInOK)

namespace ConLecheX86.F2.Prove.F1.Rn

/-- A fold of the applier keeps the store well formed and the maps' handles decoding. -/
theorem foldApp_pw {room : Room} : ∀ {rs : List LineRec} {p p' : PState} {n : Nat}, PW p →
    foldApp (applyLineMF2 room) p rs n = .ok p' → PW p'
  | [], p, p', n, hp, h => by cases h; exact hp
  | r :: rs, p, p', n, hp, h => by
    unfold foldApp at h
    cases ha : applyLineMF2 room p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 => rw [ha] at h; exact foldApp_pw (applyLineM_pw hp ha) h

/-- The input's lines are some records, applied in order. -/
theorem inputM_records {room : Room} {p p' : PState} {ls : List (List UInt8)} (h : InputM room p ls p') :
    ∃ rs, foldApp (applyLineMF2 room) p rs 0 = .ok p' := by
  obtain ⟨m', h⟩ := h
  obtain ⟨rs, -, h2⟩ := streamR_records (RenumLines.applyLineM_appSucc room) h
  obtain ⟨rs', -, h3⟩ := foldR_ok h2
  exact ⟨rs', h3⟩

/-- The name map stays non-empty. -/
theorem foldApp_nn0 {room : Room} : ∀ {rs : List LineRec} {p p' : PState} {n : Nat}, 0 < p.names.size →
    foldApp (applyLineMF2 room) p rs n = .ok p' → 0 < p'.names.size
  | [], p, p', n, hp, h => by cases h; exact hp
  | r :: rs, p, p', n, hp, h => by
    unfold foldApp at h
    cases ha : applyLineMF2 room p r n with
    | error e => rw [ha] at h; cases h
    | ok p1 => rw [ha] at h; exact foldApp_nn0 (applyLineM_nn0 hp ha) h

theorem streamInOK_of_usize (husz : USize.size = 2 ^ 64) (room : Room) : StreamInOK room := by
  intro st p p' b hwf hb hs hin
  obtain ⟨rs, hrs⟩ := inputM_records hin
  obtain ⟨m', hm⟩ := hin
  have hsz : (ByteArray.mk (bytesU b).toArray).size < USize.size := by
    show (bytesU b).toArray.size < USize.size
    simpa [bytesU, husz] using hb
  have hdata : (ByteArray.mk (bytesU b).toArray).data.toList = bytesU b := by simp
  obtain ⟨-, hle, r, -, hmap⟩ := RenumLines.parse_link_of_streamR hwf.toWF hsz hs (by rw [hdata]; exact hm)
  exact ⟨(foldApp_pw (startM_pw hwf hs) hrs).1, hle,
    fun d hd => ConLecheX86.Prove.F10.FrMain.fm_isSome_of_mapM hmap d hd,
    foldApp_nn0 (ConLecheX86.F2.Prove.F1.PgView.startM_names hs) hrs⟩

/-- On a machine with 64-bit words. -/
theorem streamInOK_closed (h64 : System.Platform.numBits = 64) (room : Room) : StreamInOK room :=
  streamInOK_of_usize (by simp [USize.size, h64]) room

end ConLecheX86.F2.Prove.F1.Rn
