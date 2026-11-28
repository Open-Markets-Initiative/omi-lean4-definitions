import Wire

/-!
# Athens Exchange Group Iocp Control Channel v5.1

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.AthexOasisControlchannelIocpV51Client

/-- Channel: one byte code -/
def Channel.codes : List UInt8 :=
  [0x43, 0x44]

inductive Channel where
  | control -- Control
  | data -- Data
  | unlisted (byte : { byte : UInt8 // byte ∉ Channel.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Channel

def toByte : Channel → UInt8
  | .control => 0x43
  | .data => 0x44
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Channel :=
  if byte = 0x43 then .control
  else .data

def ofByte (byte : UInt8) : Channel :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Channel) : ofByte value.toByte = value := by
  cases value with
  | control => decide
  | data => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Channel) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Channel × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Channel) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Channel) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Channel) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Channel

/-- State: one byte code -/
def State.codes : List UInt8 :=
  [0x42, 0x53]

inductive State where
  | begin -- Begin
  | stop -- Stop
  | unlisted (byte : { byte : UInt8 // byte ∉ State.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace State

def toByte : State → UInt8
  | .begin => 0x42
  | .stop => 0x53
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : State :=
  if byte = 0x42 then .begin
  else .stop

def ofByte (byte : UInt8) : State :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : State) : ofByte value.toByte = value := by
  cases value with
  | begin => decide
  | stop => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : State) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (State × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : State) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : State) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : State) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end State

/-- Dtype: one byte code -/
def Dtype.codes : List UInt8 :=
  [0x41, 0x4F]

inductive Dtype where
  | allRealTimeDataFeed -- All Real Time Data Feed
  | otherFeeds -- Other Feeds
  | unlisted (byte : { byte : UInt8 // byte ∉ Dtype.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Dtype

def toByte : Dtype → UInt8
  | .allRealTimeDataFeed => 0x41
  | .otherFeeds => 0x4F
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Dtype :=
  if byte = 0x41 then .allRealTimeDataFeed
  else .otherFeeds

def ofByte (byte : UInt8) : Dtype :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Dtype) : ofByte value.toByte = value := by
  cases value with
  | allRealTimeDataFeed => decide
  | otherFeeds => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Dtype) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Dtype × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Dtype) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Dtype) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Dtype) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Dtype

/-- Itype: one byte code -/
def Itype.codes : List UInt8 :=
  [0x41, 0x4F]

inductive Itype where
  | allRealTimeDataFeed -- All Real Time Data Feed
  | otherFeeds -- Other Feeds
  | unlisted (byte : { byte : UInt8 // byte ∉ Itype.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Itype

def toByte : Itype → UInt8
  | .allRealTimeDataFeed => 0x41
  | .otherFeeds => 0x4F
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Itype :=
  if byte = 0x41 then .allRealTimeDataFeed
  else .otherFeeds

def ofByte (byte : UInt8) : Itype :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Itype) : ofByte value.toByte = value := by
  cases value with
  | allRealTimeDataFeed => decide
  | otherFeeds => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Itype) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Itype × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Itype) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Itype) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Itype) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Itype

/-- Rcateg: one byte code -/
def Rcateg.codes : List UInt8 :=
  [0x47, 0x41]

inductive Rcateg where
  | allInstrumentSummaries -- All Instrument Summaries
  | allDataFeed -- All Data Feed
  | unlisted (byte : { byte : UInt8 // byte ∉ Rcateg.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Rcateg

def toByte : Rcateg → UInt8
  | .allInstrumentSummaries => 0x47
  | .allDataFeed => 0x41
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Rcateg :=
  if byte = 0x47 then .allInstrumentSummaries
  else .allDataFeed

def ofByte (byte : UInt8) : Rcateg :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Rcateg) : ofByte value.toByte = value := by
  cases value with
  | allInstrumentSummaries => decide
  | allDataFeed => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Rcateg) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Rcateg × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Rcateg) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Rcateg) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Rcateg) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Rcateg

/-- Client Login Message: 50 bytes -/
structure ClientLoginMessage where
  snum : BitVec 32
  usernamehash : Alpha 21
  userpasswordhash : Alpha 21
  randomnum : BitVec 32
  deriving DecidableEq, Repr

namespace ClientLoginMessage

def encode (message : ClientLoginMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (Alpha.encode message.usernamehash
    ++ (Alpha.encode message.userpasswordhash
    ++ (encodeUIntLE 4 message.randomnum)))

def decode (bytes : List UInt8) : Option (ClientLoginMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (usernamehash, bytes) ← Alpha.decode 21 bytes
  let (userpasswordhash, bytes) ← Alpha.decode 21 bytes
  let (randomnum, bytes) ← decodeUIntLE 4 bytes
  pure ({ snum, usernamehash, userpasswordhash, randomnum }, bytes)

@[simp] theorem encode_length (message : ClientLoginMessage) : (encode message).length = 50 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : ClientLoginMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ClientLoginMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ClientLoginMessage

/-- Client Close Connection Message: 5 bytes -/
structure ClientCloseConnectionMessage where
  snum : BitVec 32
  channel : Channel
  deriving DecidableEq, Repr

namespace ClientCloseConnectionMessage

def encode (message : ClientCloseConnectionMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (Channel.encode message.channel)

def decode (bytes : List UInt8) : Option (ClientCloseConnectionMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (channel, bytes) ← Channel.decode bytes
  pure ({ snum, channel }, bytes)

@[simp] theorem encode_length (message : ClientCloseConnectionMessage) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Channel.encode_length]

theorem encode_length_pos (message : ClientCloseConnectionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ClientCloseConnectionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Channel.decode_encode, some_bind]
  rfl

end ClientCloseConnectionMessage

/-- Client Channel Status Message: 5 bytes -/
structure ClientChannelStatusMessage where
  snum : BitVec 32
  channel : Channel
  deriving DecidableEq, Repr

namespace ClientChannelStatusMessage

def encode (message : ClientChannelStatusMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (Channel.encode message.channel)

def decode (bytes : List UInt8) : Option (ClientChannelStatusMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (channel, bytes) ← Channel.decode bytes
  pure ({ snum, channel }, bytes)

@[simp] theorem encode_length (message : ClientChannelStatusMessage) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Channel.encode_length]

theorem encode_length_pos (message : ClientChannelStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ClientChannelStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Channel.decode_encode, some_bind]
  rfl

end ClientChannelStatusMessage

/-- Client Transmission Message: 10 bytes -/
structure ClientTransmissionMessage where
  snum : BitVec 32
  state : State
  dtype : Dtype
  lstpacksent : BitVec 32
  deriving DecidableEq, Repr

namespace ClientTransmissionMessage

def encode (message : ClientTransmissionMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (State.encode message.state
    ++ (Dtype.encode message.dtype
    ++ (encodeUIntLE 4 message.lstpacksent)))

def decode (bytes : List UInt8) : Option (ClientTransmissionMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (state, bytes) ← State.decode bytes
  let (dtype, bytes) ← Dtype.decode bytes
  let (lstpacksent, bytes) ← decodeUIntLE 4 bytes
  pure ({ snum, state, dtype, lstpacksent }, bytes)

@[simp] theorem encode_length (message : ClientTransmissionMessage) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, State.encode_length, Dtype.encode_length]

theorem encode_length_pos (message : ClientTransmissionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ClientTransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, State.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Dtype.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ClientTransmissionMessage

/-- Client Retransmission Message: 19 bytes -/
structure ClientRetransmissionMessage where
  snum : BitVec 32
  state : State
  rid : BitVec 32
  itype : Itype
  rcateg : Rcateg
  rrangeb : BitVec 32
  rrangee : BitVec 32
  deriving DecidableEq, Repr

namespace ClientRetransmissionMessage

def encode (message : ClientRetransmissionMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (State.encode message.state
    ++ (encodeUIntLE 4 message.rid
    ++ (Itype.encode message.itype
    ++ (Rcateg.encode message.rcateg
    ++ (encodeUIntLE 4 message.rrangeb
    ++ (encodeUIntLE 4 message.rrangee))))))

def decode (bytes : List UInt8) : Option (ClientRetransmissionMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (state, bytes) ← State.decode bytes
  let (rid, bytes) ← decodeUIntLE 4 bytes
  let (itype, bytes) ← Itype.decode bytes
  let (rcateg, bytes) ← Rcateg.decode bytes
  let (rrangeb, bytes) ← decodeUIntLE 4 bytes
  let (rrangee, bytes) ← decodeUIntLE 4 bytes
  pure ({ snum, state, rid, itype, rcateg, rrangeb, rrangee }, bytes)

@[simp] theorem encode_length (message : ClientRetransmissionMessage) : (encode message).length = 19 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, State.encode_length, Itype.encode_length, Rcateg.encode_length]

theorem encode_length_pos (message : ClientRetransmissionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ClientRetransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, State.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Itype.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Rcateg.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ClientRetransmissionMessage

/-- Any Client Payload, selected by Client Message Type -/
inductive ClientPayload where
  | clientLoginMessage (message : ClientLoginMessage) -- "CL" 0x434C
  | clientCloseConnectionMessage (message : ClientCloseConnectionMessage) -- "CC" 0x4343
  | clientChannelStatusMessage (message : ClientChannelStatusMessage) -- "CS" 0x4353
  | clientTransmissionMessage (message : ClientTransmissionMessage) -- "CT" 0x4354
  | clientRetransmissionMessage (message : ClientRetransmissionMessage) -- "CR" 0x4352
  deriving DecidableEq, Repr

namespace ClientPayload

/-- The Client Message Type each message is sent under -/
def tag : ClientPayload → BitVec 16
  | .clientLoginMessage _ => 17228
  | .clientCloseConnectionMessage _ => 17219
  | .clientChannelStatusMessage _ => 17235
  | .clientTransmissionMessage _ => 17236
  | .clientRetransmissionMessage _ => 17234

def encode : ClientPayload → List UInt8
  | .clientLoginMessage message => ClientLoginMessage.encode message
  | .clientCloseConnectionMessage message => ClientCloseConnectionMessage.encode message
  | .clientChannelStatusMessage message => ClientChannelStatusMessage.encode message
  | .clientTransmissionMessage message => ClientTransmissionMessage.encode message
  | .clientRetransmissionMessage message => ClientRetransmissionMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ClientPayload) : (encode message).length ≤ 50 := by
  cases message with
  | clientLoginMessage inner =>
    simp only [encode, ClientLoginMessage.encode_length]
    omega
  | clientCloseConnectionMessage inner =>
    simp only [encode, ClientCloseConnectionMessage.encode_length]
    omega
  | clientChannelStatusMessage inner =>
    simp only [encode, ClientChannelStatusMessage.encode_length]
    omega
  | clientTransmissionMessage inner =>
    simp only [encode, ClientTransmissionMessage.encode_length]
    omega
  | clientRetransmissionMessage inner =>
    simp only [encode, ClientRetransmissionMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (ClientPayload × List UInt8) :=
  if tag = 17228 then (ClientLoginMessage.decode bytes).map fun (message, rest) => (.clientLoginMessage message, rest)
  else if tag = 17219 then (ClientCloseConnectionMessage.decode bytes).map fun (message, rest) => (.clientCloseConnectionMessage message, rest)
  else if tag = 17235 then (ClientChannelStatusMessage.decode bytes).map fun (message, rest) => (.clientChannelStatusMessage message, rest)
  else if tag = 17236 then (ClientTransmissionMessage.decode bytes).map fun (message, rest) => (.clientTransmissionMessage message, rest)
  else if tag = 17234 then (ClientRetransmissionMessage.decode bytes).map fun (message, rest) => (.clientRetransmissionMessage message, rest)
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

def encode (message : ClientPacket) : List UInt8 :=
  encodeUInt 2 (ClientPayload.tag message.clientPayload)
    ++ (ClientPayload.encode message.clientPayload)

def decode (bytes : List UInt8) : Option (ClientPacket × List UInt8) := do
  let (clientMessageType, bytes) ← decodeUInt 2 bytes
  let (clientPayload, bytes) ← ClientPayload.decode clientMessageType bytes
  pure ({ clientPayload }, bytes)

theorem encode_length_pos (message : ClientPacket) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ClientPacket) : (encode message).length ≤ 52 := by
  unfold encode
  cases message.clientPayload with
  | clientLoginMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, ClientLoginMessage.encode_length]
    omega
  | clientCloseConnectionMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, ClientCloseConnectionMessage.encode_length]
    omega
  | clientChannelStatusMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, ClientChannelStatusMessage.encode_length]
    omega
  | clientTransmissionMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, ClientTransmissionMessage.encode_length]
    omega
  | clientRetransmissionMessage inner =>
    simp only [ClientPayload.encode, List.length_append, encodeUInt_length, ClientRetransmissionMessage.encode_length]
    omega

@[simp] theorem decode_encode (message : ClientPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ClientPayload.decode_encode, some_bind]
  rfl

end ClientPacket

end Omi.AthexOasisControlchannelIocpV51Client
