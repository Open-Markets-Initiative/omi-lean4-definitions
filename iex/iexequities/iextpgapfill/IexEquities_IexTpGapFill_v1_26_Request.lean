import Wire

/-!
# Investors Exchange IexTp Gap Fill v1.26

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.IexIexequitiesIextpgapfillTcpV126Request

/-- Request Range Block: 16 bytes -/
structure RequestRangeBlock where
  firstMessageSequenceNumber : BitVec 64
  lastMessageSequenceNumber : BitVec 64
  deriving DecidableEq, Repr

namespace RequestRangeBlock

def encode (message : RequestRangeBlock) : List UInt8 :=
  encodeUIntLE 8 message.firstMessageSequenceNumber
    ++ (encodeUIntLE 8 message.lastMessageSequenceNumber)

def decode (bytes : List UInt8) : Option (RequestRangeBlock × List UInt8) := do
  let (firstMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let (lastMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  pure ({ firstMessageSequenceNumber, lastMessageSequenceNumber }, bytes)

@[simp] theorem encode_length (message : RequestRangeBlock) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : RequestRangeBlock) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RequestRangeBlock) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end RequestRangeBlock

/-- Request Range: 16 bytes -/
structure RequestRange where
  requestRangeBlock : RequestRangeBlock
  deriving DecidableEq, Repr

namespace RequestRange

def encode (message : RequestRange) : List UInt8 :=
  RequestRangeBlock.encode message.requestRangeBlock

def decode (bytes : List UInt8) : Option (RequestRange × List UInt8) := do
  let (requestRangeBlock, bytes) ← RequestRangeBlock.decode bytes
  pure ({ requestRangeBlock }, bytes)

@[simp] theorem encode_length (message : RequestRange) : (encode message).length = 16 := by
  unfold encode
  simp only [RequestRangeBlock.encode_length]

theorem encode_length_pos (message : RequestRange) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RequestRange) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [RequestRangeBlock.decode_encode, some_bind]
  rfl

end RequestRange

/-- Request Packet -/
structure RequestPacket where
  version : BitVec 8
  requestType : BitVec 8
  messageProtocolId : BitVec 16
  channelId : BitVec 32
  sessionId : BitVec 32
  requestRange : Bounded 4 RequestRange
  deriving DecidableEq, Repr

namespace RequestPacket

def encode (message : RequestPacket) : List UInt8 :=
  encodeUInt 1 message.version
    ++ (encodeUInt 1 message.requestType
    ++ (encodeUIntLE 2 message.messageProtocolId
    ++ (encodeUIntLE 4 message.channelId
    ++ (encodeUIntLE 4 message.sessionId
    ++ (encodeUIntLE 4 (BitVec.ofNat (8 * 4) message.requestRange.val.length)
    ++ (encodeMany RequestRange.encode message.requestRange.val))))))

def decode (bytes : List UInt8) : Option (RequestPacket × List UInt8) := do
  let (version, bytes) ← decodeUInt 1 bytes
  let (requestType, bytes) ← decodeUInt 1 bytes
  let (messageProtocolId, bytes) ← decodeUIntLE 2 bytes
  let (channelId, bytes) ← decodeUIntLE 4 bytes
  let (sessionId, bytes) ← decodeUIntLE 4 bytes
  let (requestRangeCount, bytes) ← decodeUIntLE 4 bytes
  let (requestRange_, bytes) ← decodeMany RequestRange.decode requestRangeCount.toNat bytes
  if fits_requestRange : requestRange_.length < 256 ^ 4 then
    pure ({ version, requestType, messageProtocolId, channelId, sessionId, requestRange := ⟨requestRange_, fits_requestRange⟩ }, bytes)
  else none

theorem encode_length_pos (message : RequestPacket) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : RequestPacket) : (encode message).length ≤ 68719476736 := by
  have bound_requestRange := message.requestRange.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, encodeMany_length_const RequestRange.encode 16 RequestRange.encode_length]
  omega

@[simp] theorem decode_encode (message : RequestPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 4 RequestRange.encode RequestRange.decode RequestRange.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.requestRange.length_lt]
  rfl

end RequestPacket

end Omi.IexIexequitiesIextpgapfillTcpV126Request
