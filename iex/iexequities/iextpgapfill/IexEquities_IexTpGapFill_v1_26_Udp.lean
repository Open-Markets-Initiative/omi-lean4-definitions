import Wire

/-!
# Investors Exchange IexTp Gap Fill v1.26

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: a Message Count of 0 marks Heartbeat and carries no messages; the decoder reads it as a count
and the encoder never writes it

License: MIT No Attribution
-/

namespace Omi.IexIexequitiesIextpgapfillTcpV126Udp

/-- Message -/
structure Message where
  messageType : Alpha 1
  messageData : Capped 65534
  deriving DecidableEq, Repr

namespace Message

def encodeBody (message : Message) : List UInt8 :=
  Alpha.encode message.messageType
    ++ (message.messageData.val)

def decodeBody (bytes : List UInt8) : Option Message := do
  let (messageType, bytes) ← Alpha.decode 1 bytes
  let messageData_ := bytes
  if fits_messageData : messageData_.length ≤ 65534 then
    pure { messageType, messageData := ⟨messageData_, fits_messageData⟩ }
  else none

theorem decodeBody_encodeBody (message : Message) : decodeBody (encodeBody message) = some message := by
  unfold decodeBody encodeBody
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.messageData.length_le]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : Message) : (encodeBody message).length + 0 < 256 ^ 2 := by
  have bound_messageData := message.messageData.length_le
  unfold encodeBody
  simp only [List.length_append, Alpha.encode_length]
  omega

/-- Size rule: Message Length counts the bytes after it, so it is written from the body and checked on decode -/
def encode : Message → List UInt8 :=
  encodeFramedLE 2 0 encodeBody

def decode : List UInt8 → Option (Message × List UInt8) :=
  decodeFramedAllLE 2 0 decodeBody

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramedAllLE_encodeFramedLE 2 0 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

end Message

/-- Packet -/
structure Packet where
  version : BitVec 8
  reserved : Alpha 1
  messageProtocolId : BitVec 16
  channelId : BitVec 32
  sessionId : BitVec 32
  payloadLength : BitVec 16
  streamOffset : BitVec 64
  firstMessageSequenceNumber : BitVec 64
  sendTime : BitVec 64
  message : Bounded 2 Message
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeUInt 1 message.version
    ++ (Alpha.encode message.reserved
    ++ (encodeUIntLE 2 message.messageProtocolId
    ++ (encodeUIntLE 4 message.channelId
    ++ (encodeUIntLE 4 message.sessionId
    ++ (encodeUIntLE 2 message.payloadLength
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.message.val.length)
    ++ (encodeUIntLE 8 message.streamOffset
    ++ (encodeUIntLE 8 message.firstMessageSequenceNumber
    ++ (encodeUIntLE 8 message.sendTime
    ++ (encodeMany Message.encode message.message.val))))))))))

def decode (bytes : List UInt8) : Option (Packet × List UInt8) := do
  let (version, bytes) ← decodeUInt 1 bytes
  let (reserved, bytes) ← Alpha.decode 1 bytes
  let (messageProtocolId, bytes) ← decodeUIntLE 2 bytes
  let (channelId, bytes) ← decodeUIntLE 4 bytes
  let (sessionId, bytes) ← decodeUIntLE 4 bytes
  let (payloadLength, bytes) ← decodeUIntLE 2 bytes
  let (messageCount, bytes) ← decodeUIntLE 2 bytes
  let (streamOffset, bytes) ← decodeUIntLE 8 bytes
  let (firstMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let (sendTime, bytes) ← decodeUIntLE 8 bytes
  let (message_, bytes) ← decodeMany Message.decode messageCount.toNat bytes
  if fits_message : message_.length < 256 ^ 2 then
    pure ({ version, reserved, messageProtocolId, channelId, sessionId, payloadLength, streamOffset, firstMessageSequenceNumber, sendTime, message := ⟨message_, fits_message⟩ }, bytes)
  else none

theorem encode_length_pos (message : Packet) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

@[simp] theorem decode_encode (message : Packet) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Message.encode Message.decode Message.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.message.length_lt]
  rfl

end Packet

end Omi.IexIexequitiesIextpgapfillTcpV126Udp
