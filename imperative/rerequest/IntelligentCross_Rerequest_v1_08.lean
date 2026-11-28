import Wire

/-!
# Imperative Execution Intelligent Cross Udp Rerequest v1.08

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.ImperativeIntelligentcrossRerequestAspenV108

/-- Rerequest Packet: 20 bytes -/
structure RerequestPacket where
  marketDayIdentifier : Alpha 9
  feedIdentifier : Alpha 1
  sequence : BitVec 64
  count : BitVec 16
  deriving DecidableEq, Repr

namespace RerequestPacket

def encode (message : RerequestPacket) : List UInt8 :=
  Alpha.encode message.marketDayIdentifier
    ++ (Alpha.encode message.feedIdentifier
    ++ (encodeUIntLE 8 message.sequence
    ++ (encodeUIntLE 2 message.count)))

def decode (bytes : List UInt8) : Option (RerequestPacket × List UInt8) := do
  let (marketDayIdentifier, bytes) ← Alpha.decode 9 bytes
  let (feedIdentifier, bytes) ← Alpha.decode 1 bytes
  let (sequence, bytes) ← decodeUIntLE 8 bytes
  let (count, bytes) ← decodeUIntLE 2 bytes
  pure ({ marketDayIdentifier, feedIdentifier, sequence, count }, bytes)

@[simp] theorem encode_length (message : RerequestPacket) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : RerequestPacket) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RerequestPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end RerequestPacket

end Omi.ImperativeIntelligentcrossRerequestAspenV108
