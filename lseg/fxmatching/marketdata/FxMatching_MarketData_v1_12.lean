import Wire

/-!
# London Stock Exchange Market Data v1.12

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.LsegFxmatchingMarketdataSbeV112

/-- Binary Packet Header: 20 bytes -/
structure BinaryPacketHeader where
  msgSeqNum : BitVec 64
  sendingTime : BitVec 64
  hdrLen : BitVec 8
  hdrVer : BitVec 8
  packetLen : BitVec 16
  deriving DecidableEq, Repr

namespace BinaryPacketHeader

def encode (message : BinaryPacketHeader) : List UInt8 :=
  encodeUIntLE 8 message.msgSeqNum
    ++ (encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 1 message.hdrLen
    ++ (encodeUIntLE 1 message.hdrVer
    ++ (encodeUIntLE 2 message.packetLen))))

def decode (bytes : List UInt8) : Option (BinaryPacketHeader × List UInt8) := do
  let (msgSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (hdrLen, bytes) ← decodeUIntLE 1 bytes
  let (hdrVer, bytes) ← decodeUIntLE 1 bytes
  let (packetLen, bytes) ← decodeUIntLE 2 bytes
  pure ({ msgSeqNum, sendingTime, hdrLen, hdrVer, packetLen }, bytes)

@[simp] theorem encode_length (message : BinaryPacketHeader) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : BinaryPacketHeader) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BinaryPacketHeader) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end BinaryPacketHeader

/-- Sbe Header: 8 bytes -/
structure SbeHeader where
  blockLength : BitVec 16
  templateId : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  deriving DecidableEq, Repr

namespace SbeHeader

def encode (message : SbeHeader) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 message.templateId
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version)))

def decode (bytes : List UInt8) : Option (SbeHeader × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  pure ({ blockLength, templateId, schemaId, version }, bytes)

@[simp] theorem encode_length (message : SbeHeader) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : SbeHeader) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SbeHeader) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SbeHeader

/-- Message: 8 bytes -/
structure Message where
  sbeHeader : SbeHeader
  deriving DecidableEq, Repr

namespace Message

def encode (message : Message) : List UInt8 :=
  SbeHeader.encode message.sbeHeader

def decode (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (sbeHeader, bytes) ← SbeHeader.decode bytes
  pure ({ sbeHeader }, bytes)

@[simp] theorem encode_length (message : Message) : (encode message).length = 8 := by
  unfold encode
  simp only [SbeHeader.encode_length]

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [SbeHeader.decode_encode, some_bind]
  rfl

end Message

/-- Packet -/
structure Packet where
  binaryPacketHeader : BinaryPacketHeader
  message : List Message
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  BinaryPacketHeader.encode message.binaryPacketHeader
    ++ (encodeMany Message.encode message.message)

def decode (bytes : List UInt8) : Option Packet := do
  let (binaryPacketHeader, bytes) ← BinaryPacketHeader.decode bytes
  let message ← decodeAll Message.decode bytes.length bytes
  pure { binaryPacketHeader, message }

theorem encode_length_pos (message : Packet) : (encode message).length > 0 := by
  unfold encode
  simp only [BinaryPacketHeader.encode_length, List.length_append]
  omega

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  rw [BinaryPacketHeader.decode_encode, some_bind]
  dsimp only
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end Packet

end Omi.LsegFxmatchingMarketdataSbeV112
