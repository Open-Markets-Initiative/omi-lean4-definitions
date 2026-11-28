import Wire
import Std.Tactic.BVDecide

/-!
# Euronext Stream Pro Regulatory v6.67

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Packet Flags is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Compression says whether the Optiq Message was LZ4 transformed: the bytes of a transformed
body are carried as they lie rather than read, and Compression is written from which of the two the
message holds

License: MIT No Attribution
-/

namespace Omi.EuronextOptiqStreamproregulatorySbeV667

/-- Rts 1 Pre Trade Transparency Message: 172 bytes -/
structure Rts1PreTradeTransparencyMessage where
  updateDateAndTime : Alpha 28
  instrumentIdentificationCode : Alpha 12
  side : Alpha 4
  marketMaker : Alpha 20
  price : Alpha 20
  priceCurrency : Alpha 3
  priceNotation : Alpha 4
  quantity : Alpha 20
  quantityCurrency : Alpha 3
  aggregatedNumberOfOrdersAndQuotes : Alpha 18
  venue : Alpha 4
  tradingSystemType : Alpha 4
  tradingPhase : Alpha 4
  publicationDateAndTime : Alpha 28
  deriving DecidableEq, Repr

namespace Rts1PreTradeTransparencyMessage

def encode (message : Rts1PreTradeTransparencyMessage) : List UInt8 :=
  Alpha.encode message.updateDateAndTime
    ++ (Alpha.encode message.instrumentIdentificationCode
    ++ (Alpha.encode message.side
    ++ (Alpha.encode message.marketMaker
    ++ (Alpha.encode message.price
    ++ (Alpha.encode message.priceCurrency
    ++ (Alpha.encode message.priceNotation
    ++ (Alpha.encode message.quantity
    ++ (Alpha.encode message.quantityCurrency
    ++ (Alpha.encode message.aggregatedNumberOfOrdersAndQuotes
    ++ (Alpha.encode message.venue
    ++ (Alpha.encode message.tradingSystemType
    ++ (Alpha.encode message.tradingPhase
    ++ (Alpha.encode message.publicationDateAndTime)))))))))))))

def decode (bytes : List UInt8) : Option (Rts1PreTradeTransparencyMessage × List UInt8) := do
  let (updateDateAndTime, bytes) ← Alpha.decode 28 bytes
  let (instrumentIdentificationCode, bytes) ← Alpha.decode 12 bytes
  let (side, bytes) ← Alpha.decode 4 bytes
  let (marketMaker, bytes) ← Alpha.decode 20 bytes
  let (price, bytes) ← Alpha.decode 20 bytes
  let (priceCurrency, bytes) ← Alpha.decode 3 bytes
  let (priceNotation, bytes) ← Alpha.decode 4 bytes
  let (quantity, bytes) ← Alpha.decode 20 bytes
  let (quantityCurrency, bytes) ← Alpha.decode 3 bytes
  let (aggregatedNumberOfOrdersAndQuotes, bytes) ← Alpha.decode 18 bytes
  let (venue, bytes) ← Alpha.decode 4 bytes
  let (tradingSystemType, bytes) ← Alpha.decode 4 bytes
  let (tradingPhase, bytes) ← Alpha.decode 4 bytes
  let (publicationDateAndTime, bytes) ← Alpha.decode 28 bytes
  pure ({ updateDateAndTime, instrumentIdentificationCode, side, marketMaker, price, priceCurrency, priceNotation, quantity, quantityCurrency, aggregatedNumberOfOrdersAndQuotes, venue, tradingSystemType, tradingPhase, publicationDateAndTime }, bytes)

@[simp] theorem encode_length (message : Rts1PreTradeTransparencyMessage) : (encode message).length = 172 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : Rts1PreTradeTransparencyMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Rts1PreTradeTransparencyMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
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

end Rts1PreTradeTransparencyMessage

/-- Rts 1 Post Trade Transparency Message: 287 bytes -/
structure Rts1PostTradeTransparencyMessage where
  tradingDateAndTime : Alpha 28
  instrumentIdentificationCode : Alpha 12
  price : Alpha 20
  missingPrice : Alpha 4
  priceCurrency : Alpha 3
  priceNotation : Alpha 4
  quantity : Alpha 20
  venueOfExecution : Alpha 4
  thirdCountryTradingVenueExecution : Alpha 4
  tradingSystemType : Alpha 4
  publicationDateAndTime : Alpha 28
  venueOfPublication : Alpha 4
  transactionIdentificationCode : Alpha 52
  flags : Alpha 100
  deriving DecidableEq, Repr

namespace Rts1PostTradeTransparencyMessage

def encode (message : Rts1PostTradeTransparencyMessage) : List UInt8 :=
  Alpha.encode message.tradingDateAndTime
    ++ (Alpha.encode message.instrumentIdentificationCode
    ++ (Alpha.encode message.price
    ++ (Alpha.encode message.missingPrice
    ++ (Alpha.encode message.priceCurrency
    ++ (Alpha.encode message.priceNotation
    ++ (Alpha.encode message.quantity
    ++ (Alpha.encode message.venueOfExecution
    ++ (Alpha.encode message.thirdCountryTradingVenueExecution
    ++ (Alpha.encode message.tradingSystemType
    ++ (Alpha.encode message.publicationDateAndTime
    ++ (Alpha.encode message.venueOfPublication
    ++ (Alpha.encode message.transactionIdentificationCode
    ++ (Alpha.encode message.flags)))))))))))))

def decode (bytes : List UInt8) : Option (Rts1PostTradeTransparencyMessage × List UInt8) := do
  let (tradingDateAndTime, bytes) ← Alpha.decode 28 bytes
  let (instrumentIdentificationCode, bytes) ← Alpha.decode 12 bytes
  let (price, bytes) ← Alpha.decode 20 bytes
  let (missingPrice, bytes) ← Alpha.decode 4 bytes
  let (priceCurrency, bytes) ← Alpha.decode 3 bytes
  let (priceNotation, bytes) ← Alpha.decode 4 bytes
  let (quantity, bytes) ← Alpha.decode 20 bytes
  let (venueOfExecution, bytes) ← Alpha.decode 4 bytes
  let (thirdCountryTradingVenueExecution, bytes) ← Alpha.decode 4 bytes
  let (tradingSystemType, bytes) ← Alpha.decode 4 bytes
  let (publicationDateAndTime, bytes) ← Alpha.decode 28 bytes
  let (venueOfPublication, bytes) ← Alpha.decode 4 bytes
  let (transactionIdentificationCode, bytes) ← Alpha.decode 52 bytes
  let (flags, bytes) ← Alpha.decode 100 bytes
  pure ({ tradingDateAndTime, instrumentIdentificationCode, price, missingPrice, priceCurrency, priceNotation, quantity, venueOfExecution, thirdCountryTradingVenueExecution, tradingSystemType, publicationDateAndTime, venueOfPublication, transactionIdentificationCode, flags }, bytes)

@[simp] theorem encode_length (message : Rts1PostTradeTransparencyMessage) : (encode message).length = 287 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : Rts1PostTradeTransparencyMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Rts1PostTradeTransparencyMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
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

end Rts1PostTradeTransparencyMessage

/-- Rts 2 Post Trade Transparency Message: 359 bytes -/
structure Rts2PostTradeTransparencyMessage where
  tradingDateAndTime : Alpha 28
  instrumentIdentificationCode : Alpha 12
  price : Alpha 20
  missingPrice : Alpha 4
  priceCurrency : Alpha 3
  priceNotation : Alpha 4
  quantity : Alpha 20
  quantityInMeasurementUnit : Alpha 20
  notationOfTheQuantityInMeasurementUnit : Alpha 4
  notionalAmount : Alpha 20
  notionalCurrency : Alpha 3
  venueOfExecution : Alpha 4
  thirdCountryTradingVenueExecution : Alpha 4
  publicationDateAndTime : Alpha 28
  venueOfPublication : Alpha 4
  transactionIdentificationCode : Alpha 52
  transactionToBeCleared : Alpha 5
  flags : Alpha 100
  tradingSystem : Alpha 4
  numberOfTransactions : Alpha 20
  deriving DecidableEq, Repr

namespace Rts2PostTradeTransparencyMessage

def encode (message : Rts2PostTradeTransparencyMessage) : List UInt8 :=
  Alpha.encode message.tradingDateAndTime
    ++ (Alpha.encode message.instrumentIdentificationCode
    ++ (Alpha.encode message.price
    ++ (Alpha.encode message.missingPrice
    ++ (Alpha.encode message.priceCurrency
    ++ (Alpha.encode message.priceNotation
    ++ (Alpha.encode message.quantity
    ++ (Alpha.encode message.quantityInMeasurementUnit
    ++ (Alpha.encode message.notationOfTheQuantityInMeasurementUnit
    ++ (Alpha.encode message.notionalAmount
    ++ (Alpha.encode message.notionalCurrency
    ++ (Alpha.encode message.venueOfExecution
    ++ (Alpha.encode message.thirdCountryTradingVenueExecution
    ++ (Alpha.encode message.publicationDateAndTime
    ++ (Alpha.encode message.venueOfPublication
    ++ (Alpha.encode message.transactionIdentificationCode
    ++ (Alpha.encode message.transactionToBeCleared
    ++ (Alpha.encode message.flags
    ++ (Alpha.encode message.tradingSystem
    ++ (Alpha.encode message.numberOfTransactions)))))))))))))))))))

def decode (bytes : List UInt8) : Option (Rts2PostTradeTransparencyMessage × List UInt8) := do
  let (tradingDateAndTime, bytes) ← Alpha.decode 28 bytes
  let (instrumentIdentificationCode, bytes) ← Alpha.decode 12 bytes
  let (price, bytes) ← Alpha.decode 20 bytes
  let (missingPrice, bytes) ← Alpha.decode 4 bytes
  let (priceCurrency, bytes) ← Alpha.decode 3 bytes
  let (priceNotation, bytes) ← Alpha.decode 4 bytes
  let (quantity, bytes) ← Alpha.decode 20 bytes
  let (quantityInMeasurementUnit, bytes) ← Alpha.decode 20 bytes
  let (notationOfTheQuantityInMeasurementUnit, bytes) ← Alpha.decode 4 bytes
  let (notionalAmount, bytes) ← Alpha.decode 20 bytes
  let (notionalCurrency, bytes) ← Alpha.decode 3 bytes
  let (venueOfExecution, bytes) ← Alpha.decode 4 bytes
  let (thirdCountryTradingVenueExecution, bytes) ← Alpha.decode 4 bytes
  let (publicationDateAndTime, bytes) ← Alpha.decode 28 bytes
  let (venueOfPublication, bytes) ← Alpha.decode 4 bytes
  let (transactionIdentificationCode, bytes) ← Alpha.decode 52 bytes
  let (transactionToBeCleared, bytes) ← Alpha.decode 5 bytes
  let (flags, bytes) ← Alpha.decode 100 bytes
  let (tradingSystem, bytes) ← Alpha.decode 4 bytes
  let (numberOfTransactions, bytes) ← Alpha.decode 20 bytes
  pure ({ tradingDateAndTime, instrumentIdentificationCode, price, missingPrice, priceCurrency, priceNotation, quantity, quantityInMeasurementUnit, notationOfTheQuantityInMeasurementUnit, notionalAmount, notionalCurrency, venueOfExecution, thirdCountryTradingVenueExecution, publicationDateAndTime, venueOfPublication, transactionIdentificationCode, transactionToBeCleared, flags, tradingSystem, numberOfTransactions }, bytes)

@[simp] theorem encode_length (message : Rts2PostTradeTransparencyMessage) : (encode message).length = 359 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : Rts2PostTradeTransparencyMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Rts2PostTradeTransparencyMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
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

end Rts2PostTradeTransparencyMessage

/-- Channels Configuration Message: 793 bytes -/
structure ChannelsConfigurationMessage where
  messageName : Alpha 255
  sessionTradingDay : BitVec 16
  kafkaTopicName : Alpha 20
  kafkaTopicContentLabel : Alpha 255
  dataSetFamily : Alpha 255
  environment : BitVec 8
  partitionNumber : BitVec 8
  optiqSegment : BitVec 8
  subsegment : BitVec 8
  channelType : BitVec 8
  emitterType : BitVec 8
  deriving DecidableEq, Repr

namespace ChannelsConfigurationMessage

def encode (message : ChannelsConfigurationMessage) : List UInt8 :=
  Alpha.encode message.messageName
    ++ (encodeUIntLE 2 message.sessionTradingDay
    ++ (Alpha.encode message.kafkaTopicName
    ++ (Alpha.encode message.kafkaTopicContentLabel
    ++ (Alpha.encode message.dataSetFamily
    ++ (encodeUInt 1 message.environment
    ++ (encodeUInt 1 message.partitionNumber
    ++ (encodeUInt 1 message.optiqSegment
    ++ (encodeUInt 1 message.subsegment
    ++ (encodeUInt 1 message.channelType
    ++ (encodeUInt 1 message.emitterType))))))))))

def decode (bytes : List UInt8) : Option (ChannelsConfigurationMessage × List UInt8) := do
  let (messageName, bytes) ← Alpha.decode 255 bytes
  let (sessionTradingDay, bytes) ← decodeUIntLE 2 bytes
  let (kafkaTopicName, bytes) ← Alpha.decode 20 bytes
  let (kafkaTopicContentLabel, bytes) ← Alpha.decode 255 bytes
  let (dataSetFamily, bytes) ← Alpha.decode 255 bytes
  let (environment, bytes) ← decodeUInt 1 bytes
  let (partitionNumber, bytes) ← decodeUInt 1 bytes
  let (optiqSegment, bytes) ← decodeUInt 1 bytes
  let (subsegment, bytes) ← decodeUInt 1 bytes
  let (channelType, bytes) ← decodeUInt 1 bytes
  let (emitterType, bytes) ← decodeUInt 1 bytes
  pure ({ messageName, sessionTradingDay, kafkaTopicName, kafkaTopicContentLabel, dataSetFamily, environment, partitionNumber, optiqSegment, subsegment, channelType, emitterType }, bytes)

@[simp] theorem encode_length (message : ChannelsConfigurationMessage) : (encode message).length = 793 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : ChannelsConfigurationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ChannelsConfigurationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end ChannelsConfigurationMessage

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | rts1PreTradeTransparencyMessage (message : Rts1PreTradeTransparencyMessage) -- 802
  | rts1PostTradeTransparencyMessage (message : Rts1PostTradeTransparencyMessage) -- 803
  | rts2PostTradeTransparencyMessage (message : Rts2PostTradeTransparencyMessage) -- 804
  | channelsConfigurationMessage (message : ChannelsConfigurationMessage) -- 805
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .rts1PreTradeTransparencyMessage _ => 802
  | .rts1PostTradeTransparencyMessage _ => 803
  | .rts2PostTradeTransparencyMessage _ => 804
  | .channelsConfigurationMessage _ => 805

def encode : Payload → List UInt8
  | .rts1PreTradeTransparencyMessage message => Rts1PreTradeTransparencyMessage.encode message
  | .rts1PostTradeTransparencyMessage message => Rts1PostTradeTransparencyMessage.encode message
  | .rts2PostTradeTransparencyMessage message => Rts2PostTradeTransparencyMessage.encode message
  | .channelsConfigurationMessage message => ChannelsConfigurationMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 793 := by
  cases message with
  | rts1PreTradeTransparencyMessage inner =>
    simp only [encode, Rts1PreTradeTransparencyMessage.encode_length]
    omega
  | rts1PostTradeTransparencyMessage inner =>
    simp only [encode, Rts1PostTradeTransparencyMessage.encode_length]
    omega
  | rts2PostTradeTransparencyMessage inner =>
    simp only [encode, Rts2PostTradeTransparencyMessage.encode_length]
    omega
  | channelsConfigurationMessage inner =>
    simp only [encode, ChannelsConfigurationMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 802 then (Rts1PreTradeTransparencyMessage.decode bytes).map fun (message, rest) => (.rts1PreTradeTransparencyMessage message, rest)
  else if tag = 803 then (Rts1PostTradeTransparencyMessage.decode bytes).map fun (message, rest) => (.rts1PostTradeTransparencyMessage message, rest)
  else if tag = 804 then (Rts2PostTradeTransparencyMessage.decode bytes).map fun (message, rest) => (.rts2PostTradeTransparencyMessage message, rest)
  else if tag = 805 then (ChannelsConfigurationMessage.decode bytes).map fun (message, rest) => (.channelsConfigurationMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Optiq Message -/
structure OptiqMessage where
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  payload : Payload
  deriving DecidableEq, Repr

namespace OptiqMessage

def encodeBody (message : OptiqMessage) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (Payload.tag message.payload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (Payload.encode message.payload))))

def decodeBody (bytes : List UInt8) : Option (OptiqMessage × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (payload, bytes) ← Payload.decode templateId bytes
  pure ({ blockLength, schemaId, version, payload }, bytes)

theorem decodeBody_encodeBody (message : OptiqMessage) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : OptiqMessage) : (encodeBody message).length + 2 < 256 ^ 2 := by
  unfold encodeBody
  cases message.payload with
  | rts1PreTradeTransparencyMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Rts1PreTradeTransparencyMessage.encode_length]
    omega
  | rts1PostTradeTransparencyMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Rts1PostTradeTransparencyMessage.encode_length]
    omega
  | rts2PostTradeTransparencyMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Rts2PostTradeTransparencyMessage.encode_length]
    omega
  | channelsConfigurationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ChannelsConfigurationMessage.encode_length]
    omega

/-- Size rule: Frame counts the bytes after it plus 2, so it is written from the body and checked on decode -/
def encode : OptiqMessage → List UInt8 :=
  encodeFramedLE 2 2 encodeBody

def decode : List UInt8 → Option (OptiqMessage × List UInt8) :=
  decodeFramedLE 2 2 decodeBody

@[simp] theorem decode_encode (message : OptiqMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramedLE_encodeFramedLE 2 2 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : OptiqMessage) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

end OptiqMessage

/-- Optiq Message -/
structure OptiqMessagePlain where
  optiqMessage : List OptiqMessage
  deriving DecidableEq, Repr

namespace OptiqMessagePlain

def encode (message : OptiqMessagePlain) : List UInt8 :=
  encodeMany OptiqMessage.encode message.optiqMessage

def decode (bytes : List UInt8) : Option OptiqMessagePlain := do
  let optiqMessage ← decodeAll OptiqMessage.decode bytes.length bytes
  pure { optiqMessage }

theorem decode_encode (message : OptiqMessagePlain) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany OptiqMessage.encode OptiqMessage.decode OptiqMessage.decode_encode OptiqMessage.encode_length_pos message.optiqMessage _ (encodeMany_length_ge OptiqMessage.encode OptiqMessage.encode_length_pos message.optiqMessage), some_bind]
  rfl

end OptiqMessagePlain

/-- Optiq Message -/
structure OptiqMessageLz4 where
  payload : List UInt8
  deriving DecidableEq, Repr

namespace OptiqMessageLz4

def encode (message : OptiqMessageLz4) : List UInt8 :=
  encodeMany Byte.encode message.payload

def decode (bytes : List UInt8) : Option OptiqMessageLz4 := do
  let payload ← decodeAll Byte.decode bytes.length bytes
  pure { payload }

theorem decode_encode (message : OptiqMessageLz4) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany Byte.encode Byte.decode Byte.decode_encode Byte.encode_length_pos message.payload _ (encodeMany_length_ge Byte.encode Byte.encode_length_pos message.payload), some_bind]
  rfl

end OptiqMessageLz4

/-- The Optiq Message, as it lies when Compression says it was not LZ4 transformed and as bytes when it says it was -/
inductive OptiqMessageBody where
  | plain (message : OptiqMessagePlain) -- 0
  | lz4 (message : OptiqMessageLz4) -- 1
  deriving DecidableEq, Repr

namespace OptiqMessageBody

/-- The Compression each message is sent under -/
def tag : OptiqMessageBody → BitVec 16
  | .plain _ => 0
  | .lz4 _ => 1

/-- The tag is written into its own bits of the field that carries it, and no others -/
theorem tag_inside (message : OptiqMessageBody) : tag message &&& 65534 = 0 := by
  cases message <;> (simp only [tag]; decide)

def encode : OptiqMessageBody → List UInt8
  | .plain message => OptiqMessagePlain.encode message
  | .lz4 message => OptiqMessageLz4.encode message

/-- Decoded from the whole of the frame: a message that reads to its end takes it all, any other must leave nothing -/
def decode (tag : BitVec 16) (bytes : List UInt8) : Option OptiqMessageBody :=
  if tag = 0 then (OptiqMessagePlain.decode bytes).map fun message => .plain message
  else if tag = 1 then (OptiqMessageLz4.decode bytes).map fun message => .lz4 message
  else none

theorem decode_encode (message : OptiqMessageBody) :
    decode (tag message) (encode message) = some message := by
  cases message with
  | plain message => simp [decode, encode, tag, OptiqMessagePlain.decode_encode]
  | lz4 message => simp [decode, encode, tag, OptiqMessageLz4.decode_encode]

end OptiqMessageBody

/-- Packet -/
structure Packet where
  packetTime : BitVec 64
  packetSequenceNumber : BitVec 32
  packetFlags : Masked 16 1
  channelId : BitVec 16
  optiqMessage : OptiqMessageBody
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeUIntLE 8 message.packetTime
    ++ (encodeUIntLE 4 message.packetSequenceNumber
    ++ (encodeUIntLE 2 (message.packetFlags.val ||| OptiqMessageBody.tag message.optiqMessage)
    ++ (encodeUIntLE 2 message.channelId
    ++ (OptiqMessageBody.encode message.optiqMessage))))

def decode (bytes : List UInt8) : Option Packet := do
  let (packetTime, bytes) ← decodeUIntLE 8 bytes
  let (packetSequenceNumber, bytes) ← decodeUIntLE 4 bytes
  let (packetFlags_, bytes) ← decodeUIntLE 2 bytes
  let (channelId, bytes) ← decodeUIntLE 2 bytes
  let optiqMessage ← OptiqMessageBody.decode (packetFlags_ &&& 1) bytes
  if fits_packetFlags : (packetFlags_ &&& 65534) &&& 1 = 0 then
    pure { packetTime, packetSequenceNumber, packetFlags := ⟨packetFlags_ &&& 65534, fits_packetFlags⟩, channelId, optiqMessage }
  else none

theorem encode_length_pos (message : Packet) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  generalize written_packetFlags_eq : (message.packetFlags.val ||| OptiqMessageBody.tag message.optiqMessage) = written_packetFlags
  have selected_packetFlags : written_packetFlags &&& 1 = OptiqMessageBody.tag message.optiqMessage := by
    rw [← written_packetFlags_eq]
    have clear := message.packetFlags.property
    have inside := OptiqMessageBody.tag_inside message.optiqMessage
    bv_decide
  have carried_packetFlags : written_packetFlags &&& 65534 = message.packetFlags.val := by
    rw [← written_packetFlags_eq]
    have clear := message.packetFlags.property
    have inside := OptiqMessageBody.tag_inside message.optiqMessage
    bv_decide
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [selected_packetFlags]
  rw [OptiqMessageBody.decode_encode, some_bind]
  rw [dite_eq_left (by rw [carried_packetFlags]; exact message.packetFlags.property)]
  simp only [carried_packetFlags]
  rfl

end Packet

end Omi.EuronextOptiqStreamproregulatorySbeV667
