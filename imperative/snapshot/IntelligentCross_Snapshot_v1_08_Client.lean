import Wire

/-!
# Imperative Execution Intelligent Cross Tcp Snapshot v1.08

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.ImperativeIntelligentcrossSnapshotAspenV108Client

/-- Login Message: 46 bytes -/
structure LoginMessage where
  user : Alpha 6
  pass : Alpha 10
  marketDayIdentifier : Alpha 9
  feedIdentifier : Alpha 1
  loginSequence : Alpha 20
  deriving DecidableEq, Repr

namespace LoginMessage

def encode (message : LoginMessage) : List UInt8 :=
  Alpha.encode message.user
    ++ (Alpha.encode message.pass
    ++ (Alpha.encode message.marketDayIdentifier
    ++ (Alpha.encode message.feedIdentifier
    ++ (Alpha.encode message.loginSequence))))

def decode (bytes : List UInt8) : Option (LoginMessage × List UInt8) := do
  let (user, bytes) ← Alpha.decode 6 bytes
  let (pass, bytes) ← Alpha.decode 10 bytes
  let (marketDayIdentifier, bytes) ← Alpha.decode 9 bytes
  let (feedIdentifier, bytes) ← Alpha.decode 1 bytes
  let (loginSequence, bytes) ← Alpha.decode 20 bytes
  pure ({ user, pass, marketDayIdentifier, feedIdentifier, loginSequence }, bytes)

@[simp] theorem encode_length (message : LoginMessage) : (encode message).length = 46 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : LoginMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LoginMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end LoginMessage

/-- Any Client Payload, selected by Client Message Type -/
inductive ClientPayload where
  | loginMessage (message : LoginMessage) -- "L" 0x4C
  deriving DecidableEq, Repr

namespace ClientPayload

/-- The Client Message Type each message is sent under -/
def tag : ClientPayload → BitVec 8
  | .loginMessage _ => 76

def encode : ClientPayload → List UInt8
  | .loginMessage message => LoginMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ClientPayload) : (encode message).length ≤ 46 := by
  cases message with
  | loginMessage inner =>
    simp only [encode, LoginMessage.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (ClientPayload × List UInt8) :=
  if tag = 76 then (LoginMessage.decode bytes).map fun (message, rest) => (.loginMessage message, rest)
  else none

@[simp] theorem decode_encode (message : ClientPayload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end ClientPayload

/-- Client Packet -/
structure ClientPacket where
  clientPayload : ClientPayload
  deriving DecidableEq, Repr

namespace ClientPacket

def encodeBody (message : ClientPacket) : List UInt8 :=
  encodeUInt 1 (ClientPayload.tag message.clientPayload)
    ++ (ClientPayload.encode message.clientPayload)

def decodeBody (bytes : List UInt8) : Option (ClientPacket × List UInt8) := do
  let (clientMessageType, bytes) ← decodeUInt 1 bytes
  let (clientPayload, bytes) ← ClientPayload.decode clientMessageType bytes
  pure ({ clientPayload }, bytes)

theorem decodeBody_encodeBody (message : ClientPacket) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ClientPayload.decode_encode, some_bind]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : ClientPacket) : (encodeBody message).length + 2 < 256 ^ 2 := by
  unfold encodeBody
  cases message.clientPayload with
  | loginMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, LoginMessage.encode_length]
    omega

/-- Size rule: Length counts the bytes after it plus 2, so it is written from the body and checked on decode -/
def encode : ClientPacket → List UInt8 :=
  encodeFramedLE 2 2 encodeBody

def decode : List UInt8 → Option (ClientPacket × List UInt8) :=
  decodeFramedLE 2 2 decodeBody

@[simp] theorem decode_encode (message : ClientPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramedLE_encodeFramedLE 2 2 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : ClientPacket) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

end ClientPacket

end Omi.ImperativeIntelligentcrossSnapshotAspenV108Client
