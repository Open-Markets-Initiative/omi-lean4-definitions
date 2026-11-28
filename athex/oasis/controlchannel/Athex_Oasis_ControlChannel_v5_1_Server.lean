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

namespace Omi.AthexOasisControlchannelIocpV51Server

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

/-- Errortype: one byte code -/
def Errortype.codes : List UInt8 :=
  [0x53, 0x54]

inductive Errortype where
  | systemic -- Systemic
  | transaction -- Transaction
  | unlisted (byte : { byte : UInt8 // byte ∉ Errortype.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Errortype

def toByte : Errortype → UInt8
  | .systemic => 0x53
  | .transaction => 0x54
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Errortype :=
  if byte = 0x53 then .systemic
  else .transaction

def ofByte (byte : UInt8) : Errortype :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Errortype) : ofByte value.toByte = value := by
  cases value with
  | systemic => decide
  | transaction => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Errortype) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Errortype × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Errortype) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Errortype) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Errortype) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Errortype

/-- Notiftype: one byte code -/
def Notiftype.codes : List UInt8 :=
  [0x53, 0x54]

inductive Notiftype where
  | systemic -- Systemic
  | transaction -- Transaction
  | unlisted (byte : { byte : UInt8 // byte ∉ Notiftype.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Notiftype

def toByte : Notiftype → UInt8
  | .systemic => 0x53
  | .transaction => 0x54
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Notiftype :=
  if byte = 0x53 then .systemic
  else .transaction

def ofByte (byte : UInt8) : Notiftype :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Notiftype) : ofByte value.toByte = value := by
  cases value with
  | systemic => decide
  | transaction => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Notiftype) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Notiftype × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Notiftype) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Notiftype) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Notiftype) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Notiftype

/-- Server Login Message: 6 bytes -/
structure ServerLoginMessage where
  result : BitVec 16
  snum : BitVec 32
  deriving DecidableEq, Repr

namespace ServerLoginMessage

def encode (message : ServerLoginMessage) : List UInt8 :=
  encodeUIntLE 2 message.result
    ++ (encodeUIntLE 4 message.snum)

def decode (bytes : List UInt8) : Option (ServerLoginMessage × List UInt8) := do
  let (result, bytes) ← decodeUIntLE 2 bytes
  let (snum, bytes) ← decodeUIntLE 4 bytes
  pure ({ result, snum }, bytes)

@[simp] theorem encode_length (message : ServerLoginMessage) : (encode message).length = 6 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : ServerLoginMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerLoginMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerLoginMessage

/-- Server Close Connection Message: 7 bytes -/
structure ServerCloseConnectionMessage where
  result : BitVec 16
  snum : BitVec 32
  channel : Channel
  deriving DecidableEq, Repr

namespace ServerCloseConnectionMessage

def encode (message : ServerCloseConnectionMessage) : List UInt8 :=
  encodeUIntLE 2 message.result
    ++ (encodeUIntLE 4 message.snum
    ++ (Channel.encode message.channel))

def decode (bytes : List UInt8) : Option (ServerCloseConnectionMessage × List UInt8) := do
  let (result, bytes) ← decodeUIntLE 2 bytes
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (channel, bytes) ← Channel.decode bytes
  pure ({ result, snum, channel }, bytes)

@[simp] theorem encode_length (message : ServerCloseConnectionMessage) : (encode message).length = 7 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Channel.encode_length]

theorem encode_length_pos (message : ServerCloseConnectionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerCloseConnectionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Channel.decode_encode, some_bind]
  rfl

end ServerCloseConnectionMessage

/-- Server Channel Status Message: 7 bytes -/
structure ServerChannelStatusMessage where
  result : BitVec 16
  snum : BitVec 32
  channel : Channel
  deriving DecidableEq, Repr

namespace ServerChannelStatusMessage

def encode (message : ServerChannelStatusMessage) : List UInt8 :=
  encodeUIntLE 2 message.result
    ++ (encodeUIntLE 4 message.snum
    ++ (Channel.encode message.channel))

def decode (bytes : List UInt8) : Option (ServerChannelStatusMessage × List UInt8) := do
  let (result, bytes) ← decodeUIntLE 2 bytes
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (channel, bytes) ← Channel.decode bytes
  pure ({ result, snum, channel }, bytes)

@[simp] theorem encode_length (message : ServerChannelStatusMessage) : (encode message).length = 7 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Channel.encode_length]

theorem encode_length_pos (message : ServerChannelStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerChannelStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Channel.decode_encode, some_bind]
  rfl

end ServerChannelStatusMessage

/-- Server Transmission Message: 11 bytes -/
structure ServerTransmissionMessage where
  result : BitVec 16
  snum : BitVec 32
  state : State
  lstpacksent : BitVec 32
  deriving DecidableEq, Repr

namespace ServerTransmissionMessage

def encode (message : ServerTransmissionMessage) : List UInt8 :=
  encodeUIntLE 2 message.result
    ++ (encodeUIntLE 4 message.snum
    ++ (State.encode message.state
    ++ (encodeUIntLE 4 message.lstpacksent)))

def decode (bytes : List UInt8) : Option (ServerTransmissionMessage × List UInt8) := do
  let (result, bytes) ← decodeUIntLE 2 bytes
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (state, bytes) ← State.decode bytes
  let (lstpacksent, bytes) ← decodeUIntLE 4 bytes
  pure ({ result, snum, state, lstpacksent }, bytes)

@[simp] theorem encode_length (message : ServerTransmissionMessage) : (encode message).length = 11 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, State.encode_length]

theorem encode_length_pos (message : ServerTransmissionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerTransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, State.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerTransmissionMessage

/-- Server Retransmission Message: 19 bytes -/
structure ServerRetransmissionMessage where
  result : BitVec 16
  snum : BitVec 32
  state : State
  rid : BitVec 32
  rrangeb : BitVec 32
  rrangee : BitVec 32
  deriving DecidableEq, Repr

namespace ServerRetransmissionMessage

def encode (message : ServerRetransmissionMessage) : List UInt8 :=
  encodeUIntLE 2 message.result
    ++ (encodeUIntLE 4 message.snum
    ++ (State.encode message.state
    ++ (encodeUIntLE 4 message.rid
    ++ (encodeUIntLE 4 message.rrangeb
    ++ (encodeUIntLE 4 message.rrangee)))))

def decode (bytes : List UInt8) : Option (ServerRetransmissionMessage × List UInt8) := do
  let (result, bytes) ← decodeUIntLE 2 bytes
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (state, bytes) ← State.decode bytes
  let (rid, bytes) ← decodeUIntLE 4 bytes
  let (rrangeb, bytes) ← decodeUIntLE 4 bytes
  let (rrangee, bytes) ← decodeUIntLE 4 bytes
  pure ({ result, snum, state, rid, rrangeb, rrangee }, bytes)

@[simp] theorem encode_length (message : ServerRetransmissionMessage) : (encode message).length = 19 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, State.encode_length]

theorem encode_length_pos (message : ServerRetransmissionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerRetransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, State.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerRetransmissionMessage

/-- Server Authentication Challenge Message: 8 bytes -/
structure ServerAuthenticationChallengeMessage where
  snum : BitVec 32
  randnum : BitVec 32
  deriving DecidableEq, Repr

namespace ServerAuthenticationChallengeMessage

def encode (message : ServerAuthenticationChallengeMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (encodeUIntLE 4 message.randnum)

def decode (bytes : List UInt8) : Option (ServerAuthenticationChallengeMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (randnum, bytes) ← decodeUIntLE 4 bytes
  pure ({ snum, randnum }, bytes)

@[simp] theorem encode_length (message : ServerAuthenticationChallengeMessage) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : ServerAuthenticationChallengeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerAuthenticationChallengeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerAuthenticationChallengeMessage

/-- Server General Error Message: 7 bytes -/
structure ServerGeneralErrorMessage where
  snum : BitVec 32
  errortype : Errortype
  errorid : BitVec 16
  deriving DecidableEq, Repr

namespace ServerGeneralErrorMessage

def encode (message : ServerGeneralErrorMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (Errortype.encode message.errortype
    ++ (encodeUIntLE 2 message.errorid))

def decode (bytes : List UInt8) : Option (ServerGeneralErrorMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (errortype, bytes) ← Errortype.decode bytes
  let (errorid, bytes) ← decodeUIntLE 2 bytes
  pure ({ snum, errortype, errorid }, bytes)

@[simp] theorem encode_length (message : ServerGeneralErrorMessage) : (encode message).length = 7 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Errortype.encode_length]

theorem encode_length_pos (message : ServerGeneralErrorMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerGeneralErrorMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Errortype.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerGeneralErrorMessage

/-- Server General Notification Message: 11 bytes -/
structure ServerGeneralNotificationMessage where
  snum : BitVec 32
  notiftype : Notiftype
  notifid : BitVec 16
  retrid : BitVec 32
  deriving DecidableEq, Repr

namespace ServerGeneralNotificationMessage

def encode (message : ServerGeneralNotificationMessage) : List UInt8 :=
  encodeUIntLE 4 message.snum
    ++ (Notiftype.encode message.notiftype
    ++ (encodeUIntLE 2 message.notifid
    ++ (encodeUIntLE 4 message.retrid)))

def decode (bytes : List UInt8) : Option (ServerGeneralNotificationMessage × List UInt8) := do
  let (snum, bytes) ← decodeUIntLE 4 bytes
  let (notiftype, bytes) ← Notiftype.decode bytes
  let (notifid, bytes) ← decodeUIntLE 2 bytes
  let (retrid, bytes) ← decodeUIntLE 4 bytes
  pure ({ snum, notiftype, notifid, retrid }, bytes)

@[simp] theorem encode_length (message : ServerGeneralNotificationMessage) : (encode message).length = 11 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Notiftype.encode_length]

theorem encode_length_pos (message : ServerGeneralNotificationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ServerGeneralNotificationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Notiftype.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ServerGeneralNotificationMessage

/-- Any Server Payload, selected by Server Message Type -/
inductive ServerPayload where
  | serverLoginMessage (message : ServerLoginMessage) -- "SL" 0x534C
  | serverCloseConnectionMessage (message : ServerCloseConnectionMessage) -- "SC" 0x5343
  | serverChannelStatusMessage (message : ServerChannelStatusMessage) -- "SS" 0x5353
  | serverTransmissionMessage (message : ServerTransmissionMessage) -- "ST" 0x5354
  | serverRetransmissionMessage (message : ServerRetransmissionMessage) -- "SR" 0x5352
  | serverAuthenticationChallengeMessage (message : ServerAuthenticationChallengeMessage) -- "AC" 0x4143
  | serverGeneralErrorMessage (message : ServerGeneralErrorMessage) -- "GE" 0x4745
  | serverGeneralNotificationMessage (message : ServerGeneralNotificationMessage) -- "GN" 0x474E
  deriving DecidableEq, Repr

namespace ServerPayload

/-- The Server Message Type each message is sent under -/
def tag : ServerPayload → BitVec 16
  | .serverLoginMessage _ => 21324
  | .serverCloseConnectionMessage _ => 21315
  | .serverChannelStatusMessage _ => 21331
  | .serverTransmissionMessage _ => 21332
  | .serverRetransmissionMessage _ => 21330
  | .serverAuthenticationChallengeMessage _ => 16707
  | .serverGeneralErrorMessage _ => 18245
  | .serverGeneralNotificationMessage _ => 18254

def encode : ServerPayload → List UInt8
  | .serverLoginMessage message => ServerLoginMessage.encode message
  | .serverCloseConnectionMessage message => ServerCloseConnectionMessage.encode message
  | .serverChannelStatusMessage message => ServerChannelStatusMessage.encode message
  | .serverTransmissionMessage message => ServerTransmissionMessage.encode message
  | .serverRetransmissionMessage message => ServerRetransmissionMessage.encode message
  | .serverAuthenticationChallengeMessage message => ServerAuthenticationChallengeMessage.encode message
  | .serverGeneralErrorMessage message => ServerGeneralErrorMessage.encode message
  | .serverGeneralNotificationMessage message => ServerGeneralNotificationMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ServerPayload) : (encode message).length ≤ 19 := by
  cases message with
  | serverLoginMessage inner =>
    simp only [encode, ServerLoginMessage.encode_length]
    omega
  | serverCloseConnectionMessage inner =>
    simp only [encode, ServerCloseConnectionMessage.encode_length]
    omega
  | serverChannelStatusMessage inner =>
    simp only [encode, ServerChannelStatusMessage.encode_length]
    omega
  | serverTransmissionMessage inner =>
    simp only [encode, ServerTransmissionMessage.encode_length]
    omega
  | serverRetransmissionMessage inner =>
    simp only [encode, ServerRetransmissionMessage.encode_length]
    omega
  | serverAuthenticationChallengeMessage inner =>
    simp only [encode, ServerAuthenticationChallengeMessage.encode_length]
    omega
  | serverGeneralErrorMessage inner =>
    simp only [encode, ServerGeneralErrorMessage.encode_length]
    omega
  | serverGeneralNotificationMessage inner =>
    simp only [encode, ServerGeneralNotificationMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (ServerPayload × List UInt8) :=
  if tag = 21324 then (ServerLoginMessage.decode bytes).map fun (message, rest) => (.serverLoginMessage message, rest)
  else if tag = 21315 then (ServerCloseConnectionMessage.decode bytes).map fun (message, rest) => (.serverCloseConnectionMessage message, rest)
  else if tag = 21331 then (ServerChannelStatusMessage.decode bytes).map fun (message, rest) => (.serverChannelStatusMessage message, rest)
  else if tag = 21332 then (ServerTransmissionMessage.decode bytes).map fun (message, rest) => (.serverTransmissionMessage message, rest)
  else if tag = 21330 then (ServerRetransmissionMessage.decode bytes).map fun (message, rest) => (.serverRetransmissionMessage message, rest)
  else if tag = 16707 then (ServerAuthenticationChallengeMessage.decode bytes).map fun (message, rest) => (.serverAuthenticationChallengeMessage message, rest)
  else if tag = 18245 then (ServerGeneralErrorMessage.decode bytes).map fun (message, rest) => (.serverGeneralErrorMessage message, rest)
  else if tag = 18254 then (ServerGeneralNotificationMessage.decode bytes).map fun (message, rest) => (.serverGeneralNotificationMessage message, rest)
  else none

@[simp] theorem decode_encode (message : ServerPayload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end ServerPayload

/-- Server Packet -/
structure ServerPacket where
  serverPayload : ServerPayload
  deriving DecidableEq, Repr

namespace ServerPacket

def encode (message : ServerPacket) : List UInt8 :=
  encodeUInt 2 (ServerPayload.tag message.serverPayload)
    ++ (ServerPayload.encode message.serverPayload)

def decode (bytes : List UInt8) : Option (ServerPacket × List UInt8) := do
  let (serverMessageType, bytes) ← decodeUInt 2 bytes
  let (serverPayload, bytes) ← ServerPayload.decode serverMessageType bytes
  pure ({ serverPayload }, bytes)

theorem encode_length_pos (message : ServerPacket) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ServerPacket) : (encode message).length ≤ 21 := by
  unfold encode
  cases message.serverPayload with
  | serverLoginMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerLoginMessage.encode_length]
    omega
  | serverCloseConnectionMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerCloseConnectionMessage.encode_length]
    omega
  | serverChannelStatusMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerChannelStatusMessage.encode_length]
    omega
  | serverTransmissionMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerTransmissionMessage.encode_length]
    omega
  | serverRetransmissionMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerRetransmissionMessage.encode_length]
    omega
  | serverAuthenticationChallengeMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerAuthenticationChallengeMessage.encode_length]
    omega
  | serverGeneralErrorMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerGeneralErrorMessage.encode_length]
    omega
  | serverGeneralNotificationMessage inner =>
    simp only [ServerPayload.encode, List.length_append, encodeUInt_length, ServerGeneralNotificationMessage.encode_length]
    omega

@[simp] theorem decode_encode (message : ServerPacket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ServerPayload.decode_encode, some_bind]
  rfl

end ServerPacket

end Omi.AthexOasisControlchannelIocpV51Server
