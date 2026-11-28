import Wire
import Std.Tactic.BVDecide

/-!
# Euronext Stream Pro v6.69

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Packet Flags is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Trade Qualifier is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Phase Qualifier is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Order Type Rules is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Mm Protections is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Strategy Authorized is a bit field set, proven as its 8 byte integer rather than bit by bit

Note: Compression says whether the Optiq Message was LZ4 transformed: the bytes of a transformed
body are carried as they lie rather than read, and Compression is written from which of the two the
message holds

License: MIT No Attribution
-/

namespace Omi.EuronextOptiqStreamproSbeV669

/-- Mmt Trading Mode: one byte code -/
def MmtTradingMode.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x49, 0x4B, 0x4F, 0x55, 0x50]

inductive MmtTradingMode where
  | undefinedAuctionequalUncrossing -- Undefined Auctionequal Uncrossing
  | continuousTrading -- Continuous Trading
  | atMarketCloseTrading -- At Market Close Trading
  | outofMainSessionTrading -- Outof Main Session Trading
  | tradeReportingOnExchange -- Trade Reporting On Exchange
  | tradeReportingOffExchange -- Trade Reporting Off Exchange
  | tradeReportingSystematicInternaliser -- Trade Reporting Systematic Internaliser
  | scheduledIntradayAuctionequalUncrossing -- Scheduled Intraday Auctionequal Uncrossing
  | scheduledClosingAuctionequalUncrossing -- Scheduled Closing Auctionequal Uncrossing
  | scheduledOpeningAuctionequalUncrossing -- Scheduled Opening Auctionequal Uncrossing
  | unscheduledAuctionequalUncrossing -- Unscheduled Auctionequal Uncrossing
  | onDemandAuctionequalFrequentBatchedAuction -- On Demand Auctionequal Frequent Batched Auction
  | unlisted (byte : { byte : UInt8 // byte ∉ MmtTradingMode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MmtTradingMode

def toByte : MmtTradingMode → UInt8
  | .undefinedAuctionequalUncrossing => 0x31
  | .continuousTrading => 0x32
  | .atMarketCloseTrading => 0x33
  | .outofMainSessionTrading => 0x34
  | .tradeReportingOnExchange => 0x35
  | .tradeReportingOffExchange => 0x36
  | .tradeReportingSystematicInternaliser => 0x37
  | .scheduledIntradayAuctionequalUncrossing => 0x49
  | .scheduledClosingAuctionequalUncrossing => 0x4B
  | .scheduledOpeningAuctionequalUncrossing => 0x4F
  | .unscheduledAuctionequalUncrossing => 0x55
  | .onDemandAuctionequalFrequentBatchedAuction => 0x50
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MmtTradingMode :=
  if byte = 0x31 then .undefinedAuctionequalUncrossing
  else if byte = 0x32 then .continuousTrading
  else if byte = 0x33 then .atMarketCloseTrading
  else if byte = 0x34 then .outofMainSessionTrading
  else if byte = 0x35 then .tradeReportingOnExchange
  else if byte = 0x36 then .tradeReportingOffExchange
  else if byte = 0x37 then .tradeReportingSystematicInternaliser
  else if byte = 0x49 then .scheduledIntradayAuctionequalUncrossing
  else if byte = 0x4B then .scheduledClosingAuctionequalUncrossing
  else if byte = 0x4F then .scheduledOpeningAuctionequalUncrossing
  else if byte = 0x55 then .unscheduledAuctionequalUncrossing
  else .onDemandAuctionequalFrequentBatchedAuction

def ofByte (byte : UInt8) : MmtTradingMode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MmtTradingMode) : ofByte value.toByte = value := by
  cases value with
  | undefinedAuctionequalUncrossing => decide
  | continuousTrading => decide
  | atMarketCloseTrading => decide
  | outofMainSessionTrading => decide
  | tradeReportingOnExchange => decide
  | tradeReportingOffExchange => decide
  | tradeReportingSystematicInternaliser => decide
  | scheduledIntradayAuctionequalUncrossing => decide
  | scheduledClosingAuctionequalUncrossing => decide
  | scheduledOpeningAuctionequalUncrossing => decide
  | unscheduledAuctionequalUncrossing => decide
  | onDemandAuctionequalFrequentBatchedAuction => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MmtTradingMode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MmtTradingMode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MmtTradingMode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MmtTradingMode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MmtTradingMode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MmtTradingMode

/-- Mmt Off Book Automated Indicator: one byte code -/
def MmtOffBookAutomatedIndicator.codes : List UInt8 :=
  [0x4D, 0x51, 0x2D]

inductive MmtOffBookAutomatedIndicator where
  | offBookNonAutomated -- Off Book Non Automated
  | offBookAutomated -- Off Book Automated
  | unspecifiedordoesnotapply -- Unspecifiedordoesnotapply
  | unlisted (byte : { byte : UInt8 // byte ∉ MmtOffBookAutomatedIndicator.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MmtOffBookAutomatedIndicator

def toByte : MmtOffBookAutomatedIndicator → UInt8
  | .offBookNonAutomated => 0x4D
  | .offBookAutomated => 0x51
  | .unspecifiedordoesnotapply => 0x2D
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MmtOffBookAutomatedIndicator :=
  if byte = 0x4D then .offBookNonAutomated
  else if byte = 0x51 then .offBookAutomated
  else .unspecifiedordoesnotapply

def ofByte (byte : UInt8) : MmtOffBookAutomatedIndicator :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MmtOffBookAutomatedIndicator) : ofByte value.toByte = value := by
  cases value with
  | offBookNonAutomated => decide
  | offBookAutomated => decide
  | unspecifiedordoesnotapply => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MmtOffBookAutomatedIndicator) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MmtOffBookAutomatedIndicator × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MmtOffBookAutomatedIndicator) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MmtOffBookAutomatedIndicator) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MmtOffBookAutomatedIndicator) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MmtOffBookAutomatedIndicator

/-- Block Trade Code: one byte code -/
def BlockTradeCode.codes : List UInt8 :=
  [0x42, 0x4E, 0x2D]

inductive BlockTradeCode where
  | blockTrade -- Block Trade
  | regulartradeorNegotiateddeal -- Regulartradeor Negotiateddeal
  | undefined -- Undefined
  | unlisted (byte : { byte : UInt8 // byte ∉ BlockTradeCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace BlockTradeCode

def toByte : BlockTradeCode → UInt8
  | .blockTrade => 0x42
  | .regulartradeorNegotiateddeal => 0x4E
  | .undefined => 0x2D
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : BlockTradeCode :=
  if byte = 0x42 then .blockTrade
  else if byte = 0x4E then .regulartradeorNegotiateddeal
  else .undefined

def ofByte (byte : UInt8) : BlockTradeCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : BlockTradeCode) : ofByte value.toByte = value := by
  cases value with
  | blockTrade => decide
  | regulartradeorNegotiateddeal => decide
  | undefined => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : BlockTradeCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (BlockTradeCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : BlockTradeCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : BlockTradeCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : BlockTradeCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end BlockTradeCode

/-- Type Of Market Admission: one byte code -/
def TypeOfMarketAdmission.codes : List UInt8 :=
  [0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x53, 0x36, 0x37, 0x39]

inductive TypeOfMarketAdmission where
  | instrumentstradedontheprimarymarket -- Instrumentstradedontheprimarymarket
  | instrumentstradedonthesecondarymarket -- Instrumentstradedonthesecondarymarket
  | instrumentstradedontheNewMarket -- Instrumentstradedonthe New Market
  | nonregulatedmarketinstrumentstradedonthefreemarket -- Nonregulatedmarketinstrumentstradedonthefreemarket
  | nonregulatedmarketAlternext -- Nonregulatedmarket Alternext
  | nonlisted -- Nonlisted
  | regulatedMarketNonequities -- Regulated Market Nonequities
  | regulatedMarketEquitiesSegmentA -- Regulated Market Equities Segment A
  | regulatedMarketEquitiesSegmentB -- Regulated Market Equities Segment B
  | regulatedMarketEquitiesSegmentC -- Regulated Market Equities Segment C
  | regulatedMarketAllsecuritiesSpecialSegment -- Regulated Market Allsecurities Special Segment
  | regulatedMarketEquitiesOtherinstruments -- Regulated Market Equities Otherinstruments
  | opcvmsicomInonlistedFrenchInvestmentFunds -- Opcvmsicom Inonlisted French Investment Funds
  | offMarket -- Off Market
  | goldCurrenciesandIndices -- Gold Currenciesand Indices
  | foreign -- Foreign
  | unlisted (byte : { byte : UInt8 // byte ∉ TypeOfMarketAdmission.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TypeOfMarketAdmission

def toByte : TypeOfMarketAdmission → UInt8
  | .instrumentstradedontheprimarymarket => 0x41
  | .instrumentstradedonthesecondarymarket => 0x42
  | .instrumentstradedontheNewMarket => 0x43
  | .nonregulatedmarketinstrumentstradedonthefreemarket => 0x44
  | .nonregulatedmarketAlternext => 0x45
  | .nonlisted => 0x46
  | .regulatedMarketNonequities => 0x47
  | .regulatedMarketEquitiesSegmentA => 0x48
  | .regulatedMarketEquitiesSegmentB => 0x49
  | .regulatedMarketEquitiesSegmentC => 0x4A
  | .regulatedMarketAllsecuritiesSpecialSegment => 0x4B
  | .regulatedMarketEquitiesOtherinstruments => 0x4C
  | .opcvmsicomInonlistedFrenchInvestmentFunds => 0x53
  | .offMarket => 0x36
  | .goldCurrenciesandIndices => 0x37
  | .foreign => 0x39
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TypeOfMarketAdmission :=
  if byte = 0x41 then .instrumentstradedontheprimarymarket
  else if byte = 0x42 then .instrumentstradedonthesecondarymarket
  else if byte = 0x43 then .instrumentstradedontheNewMarket
  else if byte = 0x44 then .nonregulatedmarketinstrumentstradedonthefreemarket
  else if byte = 0x45 then .nonregulatedmarketAlternext
  else if byte = 0x46 then .nonlisted
  else if byte = 0x47 then .regulatedMarketNonequities
  else if byte = 0x48 then .regulatedMarketEquitiesSegmentA
  else if byte = 0x49 then .regulatedMarketEquitiesSegmentB
  else if byte = 0x4A then .regulatedMarketEquitiesSegmentC
  else if byte = 0x4B then .regulatedMarketAllsecuritiesSpecialSegment
  else if byte = 0x4C then .regulatedMarketEquitiesOtherinstruments
  else if byte = 0x53 then .opcvmsicomInonlistedFrenchInvestmentFunds
  else if byte = 0x36 then .offMarket
  else if byte = 0x37 then .goldCurrenciesandIndices
  else .foreign

def ofByte (byte : UInt8) : TypeOfMarketAdmission :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TypeOfMarketAdmission) : ofByte value.toByte = value := by
  cases value with
  | instrumentstradedontheprimarymarket => decide
  | instrumentstradedonthesecondarymarket => decide
  | instrumentstradedontheNewMarket => decide
  | nonregulatedmarketinstrumentstradedonthefreemarket => decide
  | nonregulatedmarketAlternext => decide
  | nonlisted => decide
  | regulatedMarketNonequities => decide
  | regulatedMarketEquitiesSegmentA => decide
  | regulatedMarketEquitiesSegmentB => decide
  | regulatedMarketEquitiesSegmentC => decide
  | regulatedMarketAllsecuritiesSpecialSegment => decide
  | regulatedMarketEquitiesOtherinstruments => decide
  | opcvmsicomInonlistedFrenchInvestmentFunds => decide
  | offMarket => decide
  | goldCurrenciesandIndices => decide
  | foreign => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TypeOfMarketAdmission) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TypeOfMarketAdmission × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TypeOfMarketAdmission) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TypeOfMarketAdmission) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TypeOfMarketAdmission) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TypeOfMarketAdmission

/-- Exchange Code: one byte code -/
def ExchangeCode.codes : List UInt8 :=
  [0x41, 0x42, 0x43, 0x44, 0x46, 0x47, 0x48, 0x4A, 0x4B, 0x4D, 0x50, 0x52, 0x53, 0x59, 0x5A, 0x4E, 0x4F, 0x4C, 0x55, 0x49, 0x45, 0x54, 0x56, 0x58, 0x51, 0x57]

inductive ExchangeCode where
  | amsterdamEquityDerivatives -- Amsterdam Equity Derivatives
  | brusselsEquityDerivatives -- Brussels Equity Derivatives
  | parisEquityUnderlyings -- Paris Equity Underlyings
  | brusselsCashUnderlyings -- Brussels Cash Underlyings
  | brusselsIndexDerivatives -- Brussels Index Derivatives
  | amsterdamCashUnderlyings -- Amsterdam Cash Underlyings
  | lisbonCashUnderlyings -- Lisbon Cash Underlyings
  | parisIndexDerivatives -- Paris Index Derivatives
  | amsterdamIndexDerivatives -- Amsterdam Index Derivatives
  | lisbonIndexDerivatives -- Lisbon Index Derivatives
  | parisEquityDerivatives -- Paris Equity Derivatives
  | amsterdamCommoditiesDerivatives -- Amsterdam Commodities Derivatives
  | lisbonEquityDerivatives -- Lisbon Equity Derivatives
  | parisCommoditiesDerivatives -- Paris Commodities Derivatives
  | amsterdamCurrencyDerivatives -- Amsterdam Currency Derivatives
  | osloIndexDerivatives -- Oslo Index Derivatives
  | osloEquityDerivatives -- Oslo Equity Derivatives
  | osloCashUnderlying -- Oslo Cash Underlying
  | milanCashUnderlying -- Milan Cash Underlying
  | milanIndexDerivatives -- Milan Index Derivatives
  | milanEquityDerivatives -- Milan Equity Derivatives
  | milanInterestRateDerivatives -- Milan Interest Rate Derivatives
  | euronextAmsterdamOtherCommodities -- Euronext Amsterdam Other Commodities
  | athensEquityDerivatives -- Athens Equity Derivatives
  | athensIndexDerivatives -- Athens Index Derivatives
  | athensCashUnderlying -- Athens Cash Underlying
  | unlisted (byte : { byte : UInt8 // byte ∉ ExchangeCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ExchangeCode

def toByte : ExchangeCode → UInt8
  | .amsterdamEquityDerivatives => 0x41
  | .brusselsEquityDerivatives => 0x42
  | .parisEquityUnderlyings => 0x43
  | .brusselsCashUnderlyings => 0x44
  | .brusselsIndexDerivatives => 0x46
  | .amsterdamCashUnderlyings => 0x47
  | .lisbonCashUnderlyings => 0x48
  | .parisIndexDerivatives => 0x4A
  | .amsterdamIndexDerivatives => 0x4B
  | .lisbonIndexDerivatives => 0x4D
  | .parisEquityDerivatives => 0x50
  | .amsterdamCommoditiesDerivatives => 0x52
  | .lisbonEquityDerivatives => 0x53
  | .parisCommoditiesDerivatives => 0x59
  | .amsterdamCurrencyDerivatives => 0x5A
  | .osloIndexDerivatives => 0x4E
  | .osloEquityDerivatives => 0x4F
  | .osloCashUnderlying => 0x4C
  | .milanCashUnderlying => 0x55
  | .milanIndexDerivatives => 0x49
  | .milanEquityDerivatives => 0x45
  | .milanInterestRateDerivatives => 0x54
  | .euronextAmsterdamOtherCommodities => 0x56
  | .athensEquityDerivatives => 0x58
  | .athensIndexDerivatives => 0x51
  | .athensCashUnderlying => 0x57
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ExchangeCode :=
  if byte = 0x41 then .amsterdamEquityDerivatives
  else if byte = 0x42 then .brusselsEquityDerivatives
  else if byte = 0x43 then .parisEquityUnderlyings
  else if byte = 0x44 then .brusselsCashUnderlyings
  else if byte = 0x46 then .brusselsIndexDerivatives
  else if byte = 0x47 then .amsterdamCashUnderlyings
  else if byte = 0x48 then .lisbonCashUnderlyings
  else if byte = 0x4A then .parisIndexDerivatives
  else if byte = 0x4B then .amsterdamIndexDerivatives
  else if byte = 0x4D then .lisbonIndexDerivatives
  else if byte = 0x50 then .parisEquityDerivatives
  else if byte = 0x52 then .amsterdamCommoditiesDerivatives
  else if byte = 0x53 then .lisbonEquityDerivatives
  else if byte = 0x59 then .parisCommoditiesDerivatives
  else if byte = 0x5A then .amsterdamCurrencyDerivatives
  else if byte = 0x4E then .osloIndexDerivatives
  else if byte = 0x4F then .osloEquityDerivatives
  else if byte = 0x4C then .osloCashUnderlying
  else if byte = 0x55 then .milanCashUnderlying
  else if byte = 0x49 then .milanIndexDerivatives
  else if byte = 0x45 then .milanEquityDerivatives
  else if byte = 0x54 then .milanInterestRateDerivatives
  else if byte = 0x56 then .euronextAmsterdamOtherCommodities
  else if byte = 0x58 then .athensEquityDerivatives
  else if byte = 0x51 then .athensIndexDerivatives
  else .athensCashUnderlying

def ofByte (byte : UInt8) : ExchangeCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ExchangeCode) : ofByte value.toByte = value := by
  cases value with
  | amsterdamEquityDerivatives => decide
  | brusselsEquityDerivatives => decide
  | parisEquityUnderlyings => decide
  | brusselsCashUnderlyings => decide
  | brusselsIndexDerivatives => decide
  | amsterdamCashUnderlyings => decide
  | lisbonCashUnderlyings => decide
  | parisIndexDerivatives => decide
  | amsterdamIndexDerivatives => decide
  | lisbonIndexDerivatives => decide
  | parisEquityDerivatives => decide
  | amsterdamCommoditiesDerivatives => decide
  | lisbonEquityDerivatives => decide
  | parisCommoditiesDerivatives => decide
  | amsterdamCurrencyDerivatives => decide
  | osloIndexDerivatives => decide
  | osloEquityDerivatives => decide
  | osloCashUnderlying => decide
  | milanCashUnderlying => decide
  | milanIndexDerivatives => decide
  | milanEquityDerivatives => decide
  | milanInterestRateDerivatives => decide
  | euronextAmsterdamOtherCommodities => decide
  | athensEquityDerivatives => decide
  | athensIndexDerivatives => decide
  | athensCashUnderlying => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ExchangeCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ExchangeCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ExchangeCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ExchangeCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ExchangeCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ExchangeCode

/-- Strategy Code: one byte code -/
def StrategyCode.codes : List UInt8 :=
  [0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F, 0x50, 0x51, 0x52, 0x53, 0x56, 0x57, 0x58, 0x59, 0x5A, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6A, 0x6B, 0x6D, 0x6E, 0x70, 0x71, 0x72, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7A, 0x54, 0x55, 0x6C, 0x31, 0x32]

inductive StrategyCode where
  | jellyRoll -- Jelly Roll
  | butterfly -- Butterfly
  | callorPutCabinet -- Callor Put Cabinet
  | spread -- Spread
  | calendarSpread -- Calendar Spread
  | diagonalCalendarSpread -- Diagonal Calendar Spread
  | guts -- Guts
  | twobyOneRatioSpread -- Twoby One Ratio Spread
  | ironButterfly -- Iron Butterfly
  | combo -- Combo
  | strangle -- Strangle
  | ladder -- Ladder
  | strip -- Strip
  | straddleCalendarSpread -- Straddle Calendar Spread
  | pack -- Pack
  | diagonalStraddleCalendarSpread -- Diagonal Straddle Calendar Spread
  | simpleInterCommoditySpread -- Simple Inter Commodity Spread
  | conversionReversal -- Conversion Reversal
  | straddle -- Straddle
  | volatilityTrade -- Volatility Trade
  | condor -- Condor
  | box -- Box
  | bundle -- Bundle
  | reducedTickSpread -- Reduced Tick Spread
  | ladderversusUnderlying -- Ladderversus Underlying
  | butterflyversusUnderlying -- Butterflyversus Underlying
  | callSpreadversusPutversusUnderlying -- Call Spreadversus Putversus Underlying
  | callorPutSpreadversusUnderlying -- Callor Put Spreadversus Underlying
  | callorPutCalendarSpreadversusUnderlying -- Callor Put Calendar Spreadversus Underlying
  | callPutDiagonalCalendarSpreadversusUnderlying -- Call Put Diagonal Calendar Spreadversus Underlying
  | gutsversusUnderlying -- Gutsversus Underlying
  | twobyOneCallorPutRatioSpreadversusUnderlying -- Twoby One Callor Put Ratio Spreadversus Underlying
  | ironButterflyversusUnderlying -- Iron Butterflyversus Underlying
  | comboversusUnderlying -- Comboversus Underlying
  | strangleversusUnderlying -- Strangleversus Underlying
  | exchangeforPhysical -- Exchangefor Physical
  | straddleCalendarSpreadversusUnderlying -- Straddle Calendar Spreadversus Underlying
  | putSpreadversusCallversusUnderlying -- Put Spreadversus Callversus Underlying
  | diagonalStraddleCalendarSpreadversusUnderlying -- Diagonal Straddle Calendar Spreadversus Underlying
  | synthetic -- Synthetic
  | straddleversusUnderlying -- Straddleversus Underlying
  | condorversusUnderlying -- Condorversus Underlying
  | buyWrite -- Buy Write
  | ironCondorversusUnderlying -- Iron Condorversus Underlying
  | ironCondor -- Iron Condor
  | callSpreadversusSellaPut -- Call Spreadversus Sella Put
  | putSpreadversusSellaCall -- Put Spreadversus Sella Call
  | putStraddleversusSellaCalloraPut -- Put Straddleversus Sella Callora Put
  | icSonesidedcombinationsameexpiry -- Ic Sonesidedcombinationsameexpiry
  | icStwosidedcombinationsameexpiry -- Ic Stwosidedcombinationsameexpiry
  | ratioInterContractSpread -- Ratio Inter Contract Spread
  | callSpreadversusPutOrPutSpreadversusCall -- Call Spreadversus Put Or Put Spreadversus Call
  | ratioSpreadOption -- Ratio Spread Option
  | unlisted (byte : { byte : UInt8 // byte ∉ StrategyCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace StrategyCode

def toByte : StrategyCode → UInt8
  | .jellyRoll => 0x41
  | .butterfly => 0x42
  | .callorPutCabinet => 0x43
  | .spread => 0x44
  | .calendarSpread => 0x45
  | .diagonalCalendarSpread => 0x46
  | .guts => 0x47
  | .twobyOneRatioSpread => 0x48
  | .ironButterfly => 0x49
  | .combo => 0x4A
  | .strangle => 0x4B
  | .ladder => 0x4C
  | .strip => 0x4D
  | .straddleCalendarSpread => 0x4E
  | .pack => 0x4F
  | .diagonalStraddleCalendarSpread => 0x50
  | .simpleInterCommoditySpread => 0x51
  | .conversionReversal => 0x52
  | .straddle => 0x53
  | .volatilityTrade => 0x56
  | .condor => 0x57
  | .box => 0x58
  | .bundle => 0x59
  | .reducedTickSpread => 0x5A
  | .ladderversusUnderlying => 0x61
  | .butterflyversusUnderlying => 0x62
  | .callSpreadversusPutversusUnderlying => 0x63
  | .callorPutSpreadversusUnderlying => 0x64
  | .callorPutCalendarSpreadversusUnderlying => 0x65
  | .callPutDiagonalCalendarSpreadversusUnderlying => 0x66
  | .gutsversusUnderlying => 0x67
  | .twobyOneCallorPutRatioSpreadversusUnderlying => 0x68
  | .ironButterflyversusUnderlying => 0x69
  | .comboversusUnderlying => 0x6A
  | .strangleversusUnderlying => 0x6B
  | .exchangeforPhysical => 0x6D
  | .straddleCalendarSpreadversusUnderlying => 0x6E
  | .putSpreadversusCallversusUnderlying => 0x70
  | .diagonalStraddleCalendarSpreadversusUnderlying => 0x71
  | .synthetic => 0x72
  | .straddleversusUnderlying => 0x73
  | .condorversusUnderlying => 0x74
  | .buyWrite => 0x75
  | .ironCondorversusUnderlying => 0x76
  | .ironCondor => 0x77
  | .callSpreadversusSellaPut => 0x78
  | .putSpreadversusSellaCall => 0x79
  | .putStraddleversusSellaCalloraPut => 0x7A
  | .icSonesidedcombinationsameexpiry => 0x54
  | .icStwosidedcombinationsameexpiry => 0x55
  | .ratioInterContractSpread => 0x6C
  | .callSpreadversusPutOrPutSpreadversusCall => 0x31
  | .ratioSpreadOption => 0x32
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : StrategyCode :=
  if byte = 0x41 then .jellyRoll
  else if byte = 0x42 then .butterfly
  else if byte = 0x43 then .callorPutCabinet
  else if byte = 0x44 then .spread
  else if byte = 0x45 then .calendarSpread
  else if byte = 0x46 then .diagonalCalendarSpread
  else if byte = 0x47 then .guts
  else if byte = 0x48 then .twobyOneRatioSpread
  else if byte = 0x49 then .ironButterfly
  else if byte = 0x4A then .combo
  else if byte = 0x4B then .strangle
  else if byte = 0x4C then .ladder
  else if byte = 0x4D then .strip
  else if byte = 0x4E then .straddleCalendarSpread
  else if byte = 0x4F then .pack
  else if byte = 0x50 then .diagonalStraddleCalendarSpread
  else if byte = 0x51 then .simpleInterCommoditySpread
  else if byte = 0x52 then .conversionReversal
  else if byte = 0x53 then .straddle
  else if byte = 0x56 then .volatilityTrade
  else if byte = 0x57 then .condor
  else if byte = 0x58 then .box
  else if byte = 0x59 then .bundle
  else if byte = 0x5A then .reducedTickSpread
  else if byte = 0x61 then .ladderversusUnderlying
  else if byte = 0x62 then .butterflyversusUnderlying
  else if byte = 0x63 then .callSpreadversusPutversusUnderlying
  else if byte = 0x64 then .callorPutSpreadversusUnderlying
  else if byte = 0x65 then .callorPutCalendarSpreadversusUnderlying
  else if byte = 0x66 then .callPutDiagonalCalendarSpreadversusUnderlying
  else if byte = 0x67 then .gutsversusUnderlying
  else if byte = 0x68 then .twobyOneCallorPutRatioSpreadversusUnderlying
  else if byte = 0x69 then .ironButterflyversusUnderlying
  else if byte = 0x6A then .comboversusUnderlying
  else if byte = 0x6B then .strangleversusUnderlying
  else if byte = 0x6D then .exchangeforPhysical
  else if byte = 0x6E then .straddleCalendarSpreadversusUnderlying
  else if byte = 0x70 then .putSpreadversusCallversusUnderlying
  else if byte = 0x71 then .diagonalStraddleCalendarSpreadversusUnderlying
  else if byte = 0x72 then .synthetic
  else if byte = 0x73 then .straddleversusUnderlying
  else if byte = 0x74 then .condorversusUnderlying
  else if byte = 0x75 then .buyWrite
  else if byte = 0x76 then .ironCondorversusUnderlying
  else if byte = 0x77 then .ironCondor
  else if byte = 0x78 then .callSpreadversusSellaPut
  else if byte = 0x79 then .putSpreadversusSellaCall
  else if byte = 0x7A then .putStraddleversusSellaCalloraPut
  else if byte = 0x54 then .icSonesidedcombinationsameexpiry
  else if byte = 0x55 then .icStwosidedcombinationsameexpiry
  else if byte = 0x6C then .ratioInterContractSpread
  else if byte = 0x31 then .callSpreadversusPutOrPutSpreadversusCall
  else .ratioSpreadOption

def ofByte (byte : UInt8) : StrategyCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : StrategyCode) : ofByte value.toByte = value := by
  cases value with
  | jellyRoll => decide
  | butterfly => decide
  | callorPutCabinet => decide
  | spread => decide
  | calendarSpread => decide
  | diagonalCalendarSpread => decide
  | guts => decide
  | twobyOneRatioSpread => decide
  | ironButterfly => decide
  | combo => decide
  | strangle => decide
  | ladder => decide
  | strip => decide
  | straddleCalendarSpread => decide
  | pack => decide
  | diagonalStraddleCalendarSpread => decide
  | simpleInterCommoditySpread => decide
  | conversionReversal => decide
  | straddle => decide
  | volatilityTrade => decide
  | condor => decide
  | box => decide
  | bundle => decide
  | reducedTickSpread => decide
  | ladderversusUnderlying => decide
  | butterflyversusUnderlying => decide
  | callSpreadversusPutversusUnderlying => decide
  | callorPutSpreadversusUnderlying => decide
  | callorPutCalendarSpreadversusUnderlying => decide
  | callPutDiagonalCalendarSpreadversusUnderlying => decide
  | gutsversusUnderlying => decide
  | twobyOneCallorPutRatioSpreadversusUnderlying => decide
  | ironButterflyversusUnderlying => decide
  | comboversusUnderlying => decide
  | strangleversusUnderlying => decide
  | exchangeforPhysical => decide
  | straddleCalendarSpreadversusUnderlying => decide
  | putSpreadversusCallversusUnderlying => decide
  | diagonalStraddleCalendarSpreadversusUnderlying => decide
  | synthetic => decide
  | straddleversusUnderlying => decide
  | condorversusUnderlying => decide
  | buyWrite => decide
  | ironCondorversusUnderlying => decide
  | ironCondor => decide
  | callSpreadversusSellaPut => decide
  | putSpreadversusSellaCall => decide
  | putStraddleversusSellaCalloraPut => decide
  | icSonesidedcombinationsameexpiry => decide
  | icStwosidedcombinationsameexpiry => decide
  | ratioInterContractSpread => decide
  | callSpreadversusPutOrPutSpreadversusCall => decide
  | ratioSpreadOption => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : StrategyCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (StrategyCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : StrategyCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : StrategyCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : StrategyCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end StrategyCode

/-- Leg Buy Sell: one byte code -/
def LegBuySell.codes : List UInt8 :=
  [0x42, 0x53]

inductive LegBuySell where
  | buy -- Buy
  | sell -- Sell
  | unlisted (byte : { byte : UInt8 // byte ∉ LegBuySell.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LegBuySell

def toByte : LegBuySell → UInt8
  | .buy => 0x42
  | .sell => 0x53
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : LegBuySell :=
  if byte = 0x42 then .buy
  else .sell

def ofByte (byte : UInt8) : LegBuySell :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LegBuySell) : ofByte value.toByte = value := by
  cases value with
  | buy => decide
  | sell => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LegBuySell) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LegBuySell × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LegBuySell) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LegBuySell) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LegBuySell) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LegBuySell

/-- Contract Type: one byte code -/
def ContractType.codes : List UInt8 :=
  [0x46, 0x4F, 0x55]

inductive ContractType where
  | future -- Future
  | option -- Option
  | underlying -- Underlying
  | unlisted (byte : { byte : UInt8 // byte ∉ ContractType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ContractType

def toByte : ContractType → UInt8
  | .future => 0x46
  | .option => 0x4F
  | .underlying => 0x55
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ContractType :=
  if byte = 0x46 then .future
  else if byte = 0x4F then .option
  else .underlying

def ofByte (byte : UInt8) : ContractType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ContractType) : ofByte value.toByte = value := by
  cases value with
  | future => decide
  | option => decide
  | underlying => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ContractType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ContractType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ContractType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ContractType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ContractType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ContractType

/-- Underlying Type: one byte code -/
def UnderlyingType.codes : List UInt8 :=
  [0x41, 0x42, 0x43, 0x44, 0x46, 0x47, 0x48, 0x49, 0x4A, 0x4B, 0x4C, 0x4E, 0x4F, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x5A]

inductive UnderlyingType where
  | basketwithCommodity -- Basketwith Commodity
  | basket -- Basket
  | commodity -- Commodity
  | depositaryReceipt -- Depositary Receipt
  | future -- Future
  | currencyLeveragedIndex -- Currency Leveraged Index
  | other -- Other
  | index -- Index
  | bonds -- Bonds
  | stockDividend -- Stock Dividend
  | leveragedIndex -- Leveraged Index
  | interestRate -- Interest Rate
  | otherDerivative -- Other Derivative
  | commodityIndex -- Commodity Index
  | commodityLeveragedIndex -- Commodity Leveraged Index
  | right -- Right
  | stock -- Stock
  | credit -- Credit
  | fund -- Fund
  | currency -- Currency
  | stockWarrant -- Stock Warrant
  | exchangeRate -- Exchange Rate
  | securityLeveragedIndex -- Security Leveraged Index
  | unlisted (byte : { byte : UInt8 // byte ∉ UnderlyingType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace UnderlyingType

def toByte : UnderlyingType → UInt8
  | .basketwithCommodity => 0x41
  | .basket => 0x42
  | .commodity => 0x43
  | .depositaryReceipt => 0x44
  | .future => 0x46
  | .currencyLeveragedIndex => 0x47
  | .other => 0x48
  | .index => 0x49
  | .bonds => 0x4A
  | .stockDividend => 0x4B
  | .leveragedIndex => 0x4C
  | .interestRate => 0x4E
  | .otherDerivative => 0x4F
  | .commodityIndex => 0x50
  | .commodityLeveragedIndex => 0x51
  | .right => 0x52
  | .stock => 0x53
  | .credit => 0x54
  | .fund => 0x55
  | .currency => 0x56
  | .stockWarrant => 0x57
  | .exchangeRate => 0x58
  | .securityLeveragedIndex => 0x5A
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : UnderlyingType :=
  if byte = 0x41 then .basketwithCommodity
  else if byte = 0x42 then .basket
  else if byte = 0x43 then .commodity
  else if byte = 0x44 then .depositaryReceipt
  else if byte = 0x46 then .future
  else if byte = 0x47 then .currencyLeveragedIndex
  else if byte = 0x48 then .other
  else if byte = 0x49 then .index
  else if byte = 0x4A then .bonds
  else if byte = 0x4B then .stockDividend
  else if byte = 0x4C then .leveragedIndex
  else if byte = 0x4E then .interestRate
  else if byte = 0x4F then .otherDerivative
  else if byte = 0x50 then .commodityIndex
  else if byte = 0x51 then .commodityLeveragedIndex
  else if byte = 0x52 then .right
  else if byte = 0x53 then .stock
  else if byte = 0x54 then .credit
  else if byte = 0x55 then .fund
  else if byte = 0x56 then .currency
  else if byte = 0x57 then .stockWarrant
  else if byte = 0x58 then .exchangeRate
  else .securityLeveragedIndex

def ofByte (byte : UInt8) : UnderlyingType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : UnderlyingType) : ofByte value.toByte = value := by
  cases value with
  | basketwithCommodity => decide
  | basket => decide
  | commodity => decide
  | depositaryReceipt => decide
  | future => decide
  | currencyLeveragedIndex => decide
  | other => decide
  | index => decide
  | bonds => decide
  | stockDividend => decide
  | leveragedIndex => decide
  | interestRate => decide
  | otherDerivative => decide
  | commodityIndex => decide
  | commodityLeveragedIndex => decide
  | right => decide
  | stock => decide
  | credit => decide
  | fund => decide
  | currency => decide
  | stockWarrant => decide
  | exchangeRate => decide
  | securityLeveragedIndex => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : UnderlyingType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (UnderlyingType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : UnderlyingType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : UnderlyingType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : UnderlyingType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end UnderlyingType

/-- Start Of Day Message: 10 bytes -/
structure StartOfDayMessage where
  mdSeqNum : BitVec 64
  sessionTradingDay : BitVec 16
  deriving DecidableEq, Repr

namespace StartOfDayMessage

def encode (message : StartOfDayMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUIntLE 2 message.sessionTradingDay)

def decode (bytes : List UInt8) : Option (StartOfDayMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (sessionTradingDay, bytes) ← decodeUIntLE 2 bytes
  pure ({ mdSeqNum, sessionTradingDay }, bytes)

@[simp] theorem encode_length (message : StartOfDayMessage) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : StartOfDayMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StartOfDayMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end StartOfDayMessage

/-- End Of Day Message: 10 bytes -/
structure EndOfDayMessage where
  mdSeqNum : BitVec 64
  sessionTradingDay : BitVec 16
  deriving DecidableEq, Repr

namespace EndOfDayMessage

def encode (message : EndOfDayMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUIntLE 2 message.sessionTradingDay)

def decode (bytes : List UInt8) : Option (EndOfDayMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (sessionTradingDay, bytes) ← decodeUIntLE 2 bytes
  pure ({ mdSeqNum, sessionTradingDay }, bytes)

@[simp] theorem encode_length (message : EndOfDayMessage) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : EndOfDayMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EndOfDayMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end EndOfDayMessage

/-- Health Status Message: 16 bytes -/
structure HealthStatusMessage where
  mdSeqNum : BitVec 64
  eventTime : BitVec 64
  deriving DecidableEq, Repr

namespace HealthStatusMessage

def encode (message : HealthStatusMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUIntLE 8 message.eventTime)

def decode (bytes : List UInt8) : Option (HealthStatusMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdSeqNum, eventTime }, bytes)

@[simp] theorem encode_length (message : HealthStatusMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : HealthStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : HealthStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end HealthStatusMessage

/-- Technical Notification Message: 30 bytes -/
structure TechnicalNotificationMessage where
  mdSeqNumOptional : BitVec 64
  technicalNotificationType : BitVec 8
  rebroadcastIndicator : BitVec 8
  retransmissionStartTime : BitVec 64
  retransmissionEndTime : BitVec 64
  symbolIndexOptional : BitVec 32
  deriving DecidableEq, Repr

namespace TechnicalNotificationMessage

def encode (message : TechnicalNotificationMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNumOptional
    ++ (encodeUInt 1 message.technicalNotificationType
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUIntLE 8 message.retransmissionStartTime
    ++ (encodeUIntLE 8 message.retransmissionEndTime
    ++ (encodeUIntLE 4 message.symbolIndexOptional)))))

def decode (bytes : List UInt8) : Option (TechnicalNotificationMessage × List UInt8) := do
  let (mdSeqNumOptional, bytes) ← decodeUIntLE 8 bytes
  let (technicalNotificationType, bytes) ← decodeUInt 1 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (retransmissionStartTime, bytes) ← decodeUIntLE 8 bytes
  let (retransmissionEndTime, bytes) ← decodeUIntLE 8 bytes
  let (symbolIndexOptional, bytes) ← decodeUIntLE 4 bytes
  pure ({ mdSeqNumOptional, technicalNotificationType, rebroadcastIndicator, retransmissionStartTime, retransmissionEndTime, symbolIndexOptional }, bytes)

@[simp] theorem encode_length (message : TechnicalNotificationMessage) : (encode message).length = 30 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : TechnicalNotificationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TechnicalNotificationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end TechnicalNotificationMessage

/-- Market Update Message Updates Group: 23 bytes -/
structure MarketUpdateMessageUpdatesGroup where
  updateType : BitVec 8
  symbolIndex : BitVec 32
  numberOfOrders : BitVec 16
  price : BitVec 64
  quantity : BitVec 64
  deriving DecidableEq, Repr

namespace MarketUpdateMessageUpdatesGroup

def encode (message : MarketUpdateMessageUpdatesGroup) : List UInt8 :=
  encodeUInt 1 message.updateType
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 2 message.numberOfOrders
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 8 message.quantity))))

def decode (bytes : List UInt8) : Option (MarketUpdateMessageUpdatesGroup × List UInt8) := do
  let (updateType, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (numberOfOrders, bytes) ← decodeUIntLE 2 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 8 bytes
  pure ({ updateType, symbolIndex, numberOfOrders, price, quantity }, bytes)

@[simp] theorem encode_length (message : MarketUpdateMessageUpdatesGroup) : (encode message).length = 23 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : MarketUpdateMessageUpdatesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketUpdateMessageUpdatesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketUpdateMessageUpdatesGroup

/-- Market Update Message Updates Groups -/
structure MarketUpdateMessageUpdatesGroups where
  blockLengthUint8 : BitVec 8
  marketUpdateMessageUpdatesGroup : Bounded 1 MarketUpdateMessageUpdatesGroup
  deriving DecidableEq, Repr

namespace MarketUpdateMessageUpdatesGroups

def encode (message : MarketUpdateMessageUpdatesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketUpdateMessageUpdatesGroup.val.length)
    ++ (encodeMany MarketUpdateMessageUpdatesGroup.encode message.marketUpdateMessageUpdatesGroup.val))

def decode (bytes : List UInt8) : Option (MarketUpdateMessageUpdatesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (marketUpdateMessageUpdatesGroup_, bytes) ← decodeMany MarketUpdateMessageUpdatesGroup.decode numInGroup.toNat bytes
  if fits_marketUpdateMessageUpdatesGroup : marketUpdateMessageUpdatesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, marketUpdateMessageUpdatesGroup := ⟨marketUpdateMessageUpdatesGroup_, fits_marketUpdateMessageUpdatesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketUpdateMessageUpdatesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketUpdateMessageUpdatesGroups) : (encode message).length ≤ 5867 := by
  have bound_marketUpdateMessageUpdatesGroup := message.marketUpdateMessageUpdatesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketUpdateMessageUpdatesGroup.encode 23 MarketUpdateMessageUpdatesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketUpdateMessageUpdatesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketUpdateMessageUpdatesGroup.encode MarketUpdateMessageUpdatesGroup.decode MarketUpdateMessageUpdatesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketUpdateMessageUpdatesGroup.length_lt]
  rfl

end MarketUpdateMessageUpdatesGroups

/-- Market Update Message -/
structure MarketUpdateMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  marketUpdateMessageUpdatesGroups : MarketUpdateMessageUpdatesGroups
  deriving DecidableEq, Repr

namespace MarketUpdateMessage

def encode (message : MarketUpdateMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (MarketUpdateMessageUpdatesGroups.encode message.marketUpdateMessageUpdatesGroups))))

def decode (bytes : List UInt8) : Option (MarketUpdateMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (marketUpdateMessageUpdatesGroups, bytes) ← MarketUpdateMessageUpdatesGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, marketUpdateMessageUpdatesGroups }, bytes)

theorem encode_length_pos (message : MarketUpdateMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketUpdateMessage) : (encode message).length ≤ 5885 := by
  have bound_marketUpdateMessageUpdatesGroups := MarketUpdateMessageUpdatesGroups.encode_length_le message.marketUpdateMessageUpdatesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [MarketUpdateMessageUpdatesGroups.decode_encode, some_bind]
  rfl

end MarketUpdateMessage

/-- Price Update Message Prices Group: 31 bytes -/
structure PriceUpdateMessagePricesGroup where
  priceType : BitVec 8
  symbolIndex : BitVec 32
  price : BitVec 64
  quantity : BitVec 64
  imbalanceQty : BitVec 64
  imbalanceQtySide : BitVec 8
  priceQualifier : BitVec 8
  deriving DecidableEq, Repr

namespace PriceUpdateMessagePricesGroup

def encode (message : PriceUpdateMessagePricesGroup) : List UInt8 :=
  encodeUInt 1 message.priceType
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 8 message.price
    ++ (encodeUIntLE 8 message.quantity
    ++ (encodeUIntLE 8 message.imbalanceQty
    ++ (encodeUInt 1 message.imbalanceQtySide
    ++ (encodeUInt 1 message.priceQualifier))))))

def decode (bytes : List UInt8) : Option (PriceUpdateMessagePricesGroup × List UInt8) := do
  let (priceType, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (quantity, bytes) ← decodeUIntLE 8 bytes
  let (imbalanceQty, bytes) ← decodeUIntLE 8 bytes
  let (imbalanceQtySide, bytes) ← decodeUInt 1 bytes
  let (priceQualifier, bytes) ← decodeUInt 1 bytes
  pure ({ priceType, symbolIndex, price, quantity, imbalanceQty, imbalanceQtySide, priceQualifier }, bytes)

@[simp] theorem encode_length (message : PriceUpdateMessagePricesGroup) : (encode message).length = 31 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : PriceUpdateMessagePricesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : PriceUpdateMessagePricesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end PriceUpdateMessagePricesGroup

/-- Price Update Message Prices Groups -/
structure PriceUpdateMessagePricesGroups where
  blockLengthUint8 : BitVec 8
  priceUpdateMessagePricesGroup : Bounded 1 PriceUpdateMessagePricesGroup
  deriving DecidableEq, Repr

namespace PriceUpdateMessagePricesGroups

def encode (message : PriceUpdateMessagePricesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.priceUpdateMessagePricesGroup.val.length)
    ++ (encodeMany PriceUpdateMessagePricesGroup.encode message.priceUpdateMessagePricesGroup.val))

def decode (bytes : List UInt8) : Option (PriceUpdateMessagePricesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (priceUpdateMessagePricesGroup_, bytes) ← decodeMany PriceUpdateMessagePricesGroup.decode numInGroup.toNat bytes
  if fits_priceUpdateMessagePricesGroup : priceUpdateMessagePricesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, priceUpdateMessagePricesGroup := ⟨priceUpdateMessagePricesGroup_, fits_priceUpdateMessagePricesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : PriceUpdateMessagePricesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : PriceUpdateMessagePricesGroups) : (encode message).length ≤ 7907 := by
  have bound_priceUpdateMessagePricesGroup := message.priceUpdateMessagePricesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const PriceUpdateMessagePricesGroup.encode 31 PriceUpdateMessagePricesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : PriceUpdateMessagePricesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 PriceUpdateMessagePricesGroup.encode PriceUpdateMessagePricesGroup.decode PriceUpdateMessagePricesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.priceUpdateMessagePricesGroup.length_lt]
  rfl

end PriceUpdateMessagePricesGroups

/-- Price Update Message -/
structure PriceUpdateMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  priceUpdateMessagePricesGroups : PriceUpdateMessagePricesGroups
  deriving DecidableEq, Repr

namespace PriceUpdateMessage

def encode (message : PriceUpdateMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (PriceUpdateMessagePricesGroups.encode message.priceUpdateMessagePricesGroups))))

def decode (bytes : List UInt8) : Option (PriceUpdateMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (priceUpdateMessagePricesGroups, bytes) ← PriceUpdateMessagePricesGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, priceUpdateMessagePricesGroups }, bytes)

theorem encode_length_pos (message : PriceUpdateMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : PriceUpdateMessage) : (encode message).length ≤ 7925 := by
  have bound_priceUpdateMessagePricesGroups := PriceUpdateMessagePricesGroups.encode_length_le message.priceUpdateMessagePricesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : PriceUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [PriceUpdateMessagePricesGroups.decode_encode, some_bind]
  rfl

end PriceUpdateMessage

/-- Full Trade Information Message Commercial Full Trade Info Group: 10 bytes -/
structure FullTradeInformationMessageCommercialFullTradeInfoGroup where
  firmId : Alpha 8
  accountType : BitVec 8
  orderSide : BitVec 8
  deriving DecidableEq, Repr

namespace FullTradeInformationMessageCommercialFullTradeInfoGroup

def encode (message : FullTradeInformationMessageCommercialFullTradeInfoGroup) : List UInt8 :=
  Alpha.encode message.firmId
    ++ (encodeUInt 1 message.accountType
    ++ (encodeUInt 1 message.orderSide))

def decode (bytes : List UInt8) : Option (FullTradeInformationMessageCommercialFullTradeInfoGroup × List UInt8) := do
  let (firmId, bytes) ← Alpha.decode 8 bytes
  let (accountType, bytes) ← decodeUInt 1 bytes
  let (orderSide, bytes) ← decodeUInt 1 bytes
  pure ({ firmId, accountType, orderSide }, bytes)

@[simp] theorem encode_length (message : FullTradeInformationMessageCommercialFullTradeInfoGroup) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : FullTradeInformationMessageCommercialFullTradeInfoGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FullTradeInformationMessageCommercialFullTradeInfoGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end FullTradeInformationMessageCommercialFullTradeInfoGroup

/-- Full Trade Information Message Commercial Full Trade Info Groups -/
structure FullTradeInformationMessageCommercialFullTradeInfoGroups where
  blockLengthUint8 : BitVec 8
  fullTradeInformationMessageCommercialFullTradeInfoGroup : Bounded 1 FullTradeInformationMessageCommercialFullTradeInfoGroup
  deriving DecidableEq, Repr

namespace FullTradeInformationMessageCommercialFullTradeInfoGroups

def encode (message : FullTradeInformationMessageCommercialFullTradeInfoGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.fullTradeInformationMessageCommercialFullTradeInfoGroup.val.length)
    ++ (encodeMany FullTradeInformationMessageCommercialFullTradeInfoGroup.encode message.fullTradeInformationMessageCommercialFullTradeInfoGroup.val))

def decode (bytes : List UInt8) : Option (FullTradeInformationMessageCommercialFullTradeInfoGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (fullTradeInformationMessageCommercialFullTradeInfoGroup_, bytes) ← decodeMany FullTradeInformationMessageCommercialFullTradeInfoGroup.decode numInGroup.toNat bytes
  if fits_fullTradeInformationMessageCommercialFullTradeInfoGroup : fullTradeInformationMessageCommercialFullTradeInfoGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, fullTradeInformationMessageCommercialFullTradeInfoGroup := ⟨fullTradeInformationMessageCommercialFullTradeInfoGroup_, fits_fullTradeInformationMessageCommercialFullTradeInfoGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : FullTradeInformationMessageCommercialFullTradeInfoGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : FullTradeInformationMessageCommercialFullTradeInfoGroups) : (encode message).length ≤ 2552 := by
  have bound_fullTradeInformationMessageCommercialFullTradeInfoGroup := message.fullTradeInformationMessageCommercialFullTradeInfoGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const FullTradeInformationMessageCommercialFullTradeInfoGroup.encode 10 FullTradeInformationMessageCommercialFullTradeInfoGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : FullTradeInformationMessageCommercialFullTradeInfoGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 FullTradeInformationMessageCommercialFullTradeInfoGroup.encode FullTradeInformationMessageCommercialFullTradeInfoGroup.decode FullTradeInformationMessageCommercialFullTradeInfoGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.fullTradeInformationMessageCommercialFullTradeInfoGroup.length_lt]
  rfl

end FullTradeInformationMessageCommercialFullTradeInfoGroups

/-- Full Trade Information Message -/
structure FullTradeInformationMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  symbolIndexOptional : BitVec 32
  tradingDateTime : Alpha 27
  publicationDateTime : Alpha 27
  tradeType : BitVec 8
  mifidInstrumentIdType : Alpha 4
  mifidInstrumentId : Alpha 12
  mifidExecutionId : Alpha 52
  mifidPrice : Alpha 20
  mifidQuantity : Alpha 20
  mifidPriceNotation : Alpha 4
  mifidCurrency : Alpha 3
  miFidQtyinMsrmtUnitNotation : Alpha 25
  mifidQuantityMeasurementUnit : Alpha 20
  miFidNotionalAmount : Alpha 20
  notionalCurrency : Alpha 3
  miFidClearingFlag : Alpha 5
  mmtMarketMechanism : BitVec 8
  mmtTradingMode : MmtTradingMode
  mmtTransactionCategory : Alpha 4
  mmtNegotiationIndicator : Alpha 4
  mmtAgencyCrossTradeIndicator : Alpha 4
  mmtModificationIndicator : Alpha 4
  mmtBenchmarkIndicator : Alpha 4
  mmtSpecialDividendIndicator : Alpha 4
  mmtOffBookAutomatedIndicator : MmtOffBookAutomatedIndicator
  mmtContributiontoPrice : Alpha 4
  mmtAlgorithmicIndicator : Alpha 4
  mmtPublicationMode : Alpha 4
  mmtPostTradeDeferral : Alpha 4
  mmtDuplicativeIndicator : Alpha 4
  tradeQualifier : BitVec 8
  transactionType : BitVec 8
  effectiveDateIndicator : BitVec 8
  blockTradeCode : BlockTradeCode
  tradeReference : Alpha 30
  originalReportTimestamp : BitVec 64
  transparencyIndicator : BitVec 8
  currencyCoefficient : BitVec 32
  priceMultiplier : BitVec 32
  priceMultiplierDecimals : BitVec 8
  venue : Alpha 11
  startTimeVwap : BitVec 32
  endTimeVwap : BitVec 32
  miFidEmissionAllowanceType : Alpha 4
  marketOfReferenceMic : Alpha 4
  evaluatedPrice : BitVec 64
  messagePriceNotation : BitVec 8
  settlementDate : BitVec 16
  repoSettlementDate : BitVec 16
  tradeUniqueIdentifier : Alpha 16
  missingPrice : Alpha 4
  mmtPreTradeTransparencyWaiverRelatedtoSizeandScale : Alpha 4
  mmtPortfolioTransactionIndicator : Alpha 4
  mmtContingentTransactionIndicator : Alpha 4
  mmtPublicationModeIlliquid : Alpha 4
  mmtPublicationModeSizeSpecific : Alpha 4
  venueofPublication : Alpha 4
  postTradeDeferralFlags : Alpha 4
  fullTradeInformationMessageCommercialFullTradeInfoGroups : FullTradeInformationMessageCommercialFullTradeInfoGroups
  deriving DecidableEq, Repr

namespace FullTradeInformationMessage

def encode (message : FullTradeInformationMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (encodeUIntLE 4 message.symbolIndexOptional
    ++ (Alpha.encode message.tradingDateTime
    ++ (Alpha.encode message.publicationDateTime
    ++ (encodeUInt 1 message.tradeType
    ++ (Alpha.encode message.mifidInstrumentIdType
    ++ (Alpha.encode message.mifidInstrumentId
    ++ (Alpha.encode message.mifidExecutionId
    ++ (Alpha.encode message.mifidPrice
    ++ (Alpha.encode message.mifidQuantity
    ++ (Alpha.encode message.mifidPriceNotation
    ++ (Alpha.encode message.mifidCurrency
    ++ (Alpha.encode message.miFidQtyinMsrmtUnitNotation
    ++ (Alpha.encode message.mifidQuantityMeasurementUnit
    ++ (Alpha.encode message.miFidNotionalAmount
    ++ (Alpha.encode message.notionalCurrency
    ++ (Alpha.encode message.miFidClearingFlag
    ++ (encodeUInt 1 message.mmtMarketMechanism
    ++ (MmtTradingMode.encode message.mmtTradingMode
    ++ (Alpha.encode message.mmtTransactionCategory
    ++ (Alpha.encode message.mmtNegotiationIndicator
    ++ (Alpha.encode message.mmtAgencyCrossTradeIndicator
    ++ (Alpha.encode message.mmtModificationIndicator
    ++ (Alpha.encode message.mmtBenchmarkIndicator
    ++ (Alpha.encode message.mmtSpecialDividendIndicator
    ++ (MmtOffBookAutomatedIndicator.encode message.mmtOffBookAutomatedIndicator
    ++ (Alpha.encode message.mmtContributiontoPrice
    ++ (Alpha.encode message.mmtAlgorithmicIndicator
    ++ (Alpha.encode message.mmtPublicationMode
    ++ (Alpha.encode message.mmtPostTradeDeferral
    ++ (Alpha.encode message.mmtDuplicativeIndicator
    ++ (encodeUIntLE 1 message.tradeQualifier
    ++ (encodeUInt 1 message.transactionType
    ++ (encodeUInt 1 message.effectiveDateIndicator
    ++ (BlockTradeCode.encode message.blockTradeCode
    ++ (Alpha.encode message.tradeReference
    ++ (encodeUIntLE 8 message.originalReportTimestamp
    ++ (encodeUInt 1 message.transparencyIndicator
    ++ (encodeUIntLE 4 message.currencyCoefficient
    ++ (encodeUIntLE 4 message.priceMultiplier
    ++ (encodeUInt 1 message.priceMultiplierDecimals
    ++ (Alpha.encode message.venue
    ++ (encodeUIntLE 4 message.startTimeVwap
    ++ (encodeUIntLE 4 message.endTimeVwap
    ++ (Alpha.encode message.miFidEmissionAllowanceType
    ++ (Alpha.encode message.marketOfReferenceMic
    ++ (encodeUIntLE 8 message.evaluatedPrice
    ++ (encodeUInt 1 message.messagePriceNotation
    ++ (encodeUIntLE 2 message.settlementDate
    ++ (encodeUIntLE 2 message.repoSettlementDate
    ++ (Alpha.encode message.tradeUniqueIdentifier
    ++ (Alpha.encode message.missingPrice
    ++ (Alpha.encode message.mmtPreTradeTransparencyWaiverRelatedtoSizeandScale
    ++ (Alpha.encode message.mmtPortfolioTransactionIndicator
    ++ (Alpha.encode message.mmtContingentTransactionIndicator
    ++ (Alpha.encode message.mmtPublicationModeIlliquid
    ++ (Alpha.encode message.mmtPublicationModeSizeSpecific
    ++ (Alpha.encode message.venueofPublication
    ++ (Alpha.encode message.postTradeDeferralFlags
    ++ (FullTradeInformationMessageCommercialFullTradeInfoGroups.encode message.fullTradeInformationMessageCommercialFullTradeInfoGroups))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (FullTradeInformationMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (symbolIndexOptional, bytes) ← decodeUIntLE 4 bytes
  let (tradingDateTime, bytes) ← Alpha.decode 27 bytes
  let (publicationDateTime, bytes) ← Alpha.decode 27 bytes
  let (tradeType, bytes) ← decodeUInt 1 bytes
  let (mifidInstrumentIdType, bytes) ← Alpha.decode 4 bytes
  let (mifidInstrumentId, bytes) ← Alpha.decode 12 bytes
  let (mifidExecutionId, bytes) ← Alpha.decode 52 bytes
  let (mifidPrice, bytes) ← Alpha.decode 20 bytes
  let (mifidQuantity, bytes) ← Alpha.decode 20 bytes
  let (mifidPriceNotation, bytes) ← Alpha.decode 4 bytes
  let (mifidCurrency, bytes) ← Alpha.decode 3 bytes
  let (miFidQtyinMsrmtUnitNotation, bytes) ← Alpha.decode 25 bytes
  let (mifidQuantityMeasurementUnit, bytes) ← Alpha.decode 20 bytes
  let (miFidNotionalAmount, bytes) ← Alpha.decode 20 bytes
  let (notionalCurrency, bytes) ← Alpha.decode 3 bytes
  let (miFidClearingFlag, bytes) ← Alpha.decode 5 bytes
  let (mmtMarketMechanism, bytes) ← decodeUInt 1 bytes
  let (mmtTradingMode, bytes) ← MmtTradingMode.decode bytes
  let (mmtTransactionCategory, bytes) ← Alpha.decode 4 bytes
  let (mmtNegotiationIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtAgencyCrossTradeIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtModificationIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtBenchmarkIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtSpecialDividendIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtOffBookAutomatedIndicator, bytes) ← MmtOffBookAutomatedIndicator.decode bytes
  let (mmtContributiontoPrice, bytes) ← Alpha.decode 4 bytes
  let (mmtAlgorithmicIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtPublicationMode, bytes) ← Alpha.decode 4 bytes
  let (mmtPostTradeDeferral, bytes) ← Alpha.decode 4 bytes
  let (mmtDuplicativeIndicator, bytes) ← Alpha.decode 4 bytes
  let (tradeQualifier, bytes) ← decodeUIntLE 1 bytes
  let (transactionType, bytes) ← decodeUInt 1 bytes
  let (effectiveDateIndicator, bytes) ← decodeUInt 1 bytes
  let (blockTradeCode, bytes) ← BlockTradeCode.decode bytes
  let (tradeReference, bytes) ← Alpha.decode 30 bytes
  let (originalReportTimestamp, bytes) ← decodeUIntLE 8 bytes
  let (transparencyIndicator, bytes) ← decodeUInt 1 bytes
  let (currencyCoefficient, bytes) ← decodeUIntLE 4 bytes
  let (priceMultiplier, bytes) ← decodeUIntLE 4 bytes
  let (priceMultiplierDecimals, bytes) ← decodeUInt 1 bytes
  let (venue, bytes) ← Alpha.decode 11 bytes
  let (startTimeVwap, bytes) ← decodeUIntLE 4 bytes
  let (endTimeVwap, bytes) ← decodeUIntLE 4 bytes
  let (miFidEmissionAllowanceType, bytes) ← Alpha.decode 4 bytes
  let (marketOfReferenceMic, bytes) ← Alpha.decode 4 bytes
  let (evaluatedPrice, bytes) ← decodeUIntLE 8 bytes
  let (messagePriceNotation, bytes) ← decodeUInt 1 bytes
  let (settlementDate, bytes) ← decodeUIntLE 2 bytes
  let (repoSettlementDate, bytes) ← decodeUIntLE 2 bytes
  let (tradeUniqueIdentifier, bytes) ← Alpha.decode 16 bytes
  let (missingPrice, bytes) ← Alpha.decode 4 bytes
  let (mmtPreTradeTransparencyWaiverRelatedtoSizeandScale, bytes) ← Alpha.decode 4 bytes
  let (mmtPortfolioTransactionIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtContingentTransactionIndicator, bytes) ← Alpha.decode 4 bytes
  let (mmtPublicationModeIlliquid, bytes) ← Alpha.decode 4 bytes
  let (mmtPublicationModeSizeSpecific, bytes) ← Alpha.decode 4 bytes
  let (venueofPublication, bytes) ← Alpha.decode 4 bytes
  let (postTradeDeferralFlags, bytes) ← Alpha.decode 4 bytes
  let (fullTradeInformationMessageCommercialFullTradeInfoGroups, bytes) ← FullTradeInformationMessageCommercialFullTradeInfoGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, symbolIndexOptional, tradingDateTime, publicationDateTime, tradeType, mifidInstrumentIdType, mifidInstrumentId, mifidExecutionId, mifidPrice, mifidQuantity, mifidPriceNotation, mifidCurrency, miFidQtyinMsrmtUnitNotation, mifidQuantityMeasurementUnit, miFidNotionalAmount, notionalCurrency, miFidClearingFlag, mmtMarketMechanism, mmtTradingMode, mmtTransactionCategory, mmtNegotiationIndicator, mmtAgencyCrossTradeIndicator, mmtModificationIndicator, mmtBenchmarkIndicator, mmtSpecialDividendIndicator, mmtOffBookAutomatedIndicator, mmtContributiontoPrice, mmtAlgorithmicIndicator, mmtPublicationMode, mmtPostTradeDeferral, mmtDuplicativeIndicator, tradeQualifier, transactionType, effectiveDateIndicator, blockTradeCode, tradeReference, originalReportTimestamp, transparencyIndicator, currencyCoefficient, priceMultiplier, priceMultiplierDecimals, venue, startTimeVwap, endTimeVwap, miFidEmissionAllowanceType, marketOfReferenceMic, evaluatedPrice, messagePriceNotation, settlementDate, repoSettlementDate, tradeUniqueIdentifier, missingPrice, mmtPreTradeTransparencyWaiverRelatedtoSizeandScale, mmtPortfolioTransactionIndicator, mmtContingentTransactionIndicator, mmtPublicationModeIlliquid, mmtPublicationModeSizeSpecific, venueofPublication, postTradeDeferralFlags, fullTradeInformationMessageCommercialFullTradeInfoGroups }, bytes)

theorem encode_length_pos (message : FullTradeInformationMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : FullTradeInformationMessage) : (encode message).length ≤ 3004 := by
  have bound_fullTradeInformationMessageCommercialFullTradeInfoGroups := FullTradeInformationMessageCommercialFullTradeInfoGroups.encode_length_le message.fullTradeInformationMessageCommercialFullTradeInfoGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, MmtTradingMode.encode_length, MmtOffBookAutomatedIndicator.encode_length, BlockTradeCode.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : FullTradeInformationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MmtTradingMode.decode_encode, some_bind]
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
  rw [List.append_assoc, MmtOffBookAutomatedIndicator.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, BlockTradeCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [FullTradeInformationMessageCommercialFullTradeInfoGroups.decode_encode, some_bind]
  rfl

end FullTradeInformationMessage

/-- Market Status Change Message Market States Group: 33 bytes -/
structure MarketStatusChangeMessageMarketStatesGroup where
  changeType : BitVec 8
  symbolIndex : BitVec 32
  eventTime : BitVec 64
  bookState : BitVec 8
  statusReason : BitVec 8
  phaseQualifier : BitVec 16
  tradingPeriodOptional : BitVec 8
  tradingSide : BitVec 8
  priceLimits : BitVec 8
  quoteSpreadMultiplier : BitVec 8
  orderEntryQualifier : BitVec 8
  session : BitVec 8
  scheduledEvent : BitVec 8
  scheduledEventTime : BitVec 64
  instrumentState : BitVec 8
  deriving DecidableEq, Repr

namespace MarketStatusChangeMessageMarketStatesGroup

def encode (message : MarketStatusChangeMessageMarketStatesGroup) : List UInt8 :=
  encodeUInt 1 message.changeType
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 8 message.eventTime
    ++ (encodeUInt 1 message.bookState
    ++ (encodeUInt 1 message.statusReason
    ++ (encodeUIntLE 2 message.phaseQualifier
    ++ (encodeUInt 1 message.tradingPeriodOptional
    ++ (encodeUInt 1 message.tradingSide
    ++ (encodeUInt 1 message.priceLimits
    ++ (encodeUInt 1 message.quoteSpreadMultiplier
    ++ (encodeUInt 1 message.orderEntryQualifier
    ++ (encodeUInt 1 message.session
    ++ (encodeUInt 1 message.scheduledEvent
    ++ (encodeUIntLE 8 message.scheduledEventTime
    ++ (encodeUInt 1 message.instrumentState))))))))))))))

def decode (bytes : List UInt8) : Option (MarketStatusChangeMessageMarketStatesGroup × List UInt8) := do
  let (changeType, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (bookState, bytes) ← decodeUInt 1 bytes
  let (statusReason, bytes) ← decodeUInt 1 bytes
  let (phaseQualifier, bytes) ← decodeUIntLE 2 bytes
  let (tradingPeriodOptional, bytes) ← decodeUInt 1 bytes
  let (tradingSide, bytes) ← decodeUInt 1 bytes
  let (priceLimits, bytes) ← decodeUInt 1 bytes
  let (quoteSpreadMultiplier, bytes) ← decodeUInt 1 bytes
  let (orderEntryQualifier, bytes) ← decodeUInt 1 bytes
  let (session, bytes) ← decodeUInt 1 bytes
  let (scheduledEvent, bytes) ← decodeUInt 1 bytes
  let (scheduledEventTime, bytes) ← decodeUIntLE 8 bytes
  let (instrumentState, bytes) ← decodeUInt 1 bytes
  pure ({ changeType, symbolIndex, eventTime, bookState, statusReason, phaseQualifier, tradingPeriodOptional, tradingSide, priceLimits, quoteSpreadMultiplier, orderEntryQualifier, session, scheduledEvent, scheduledEventTime, instrumentState }, bytes)

@[simp] theorem encode_length (message : MarketStatusChangeMessageMarketStatesGroup) : (encode message).length = 33 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : MarketStatusChangeMessageMarketStatesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketStatusChangeMessageMarketStatesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketStatusChangeMessageMarketStatesGroup

/-- Market Status Change Message Market States Groups -/
structure MarketStatusChangeMessageMarketStatesGroups where
  blockLengthUint8 : BitVec 8
  marketStatusChangeMessageMarketStatesGroup : Bounded 1 MarketStatusChangeMessageMarketStatesGroup
  deriving DecidableEq, Repr

namespace MarketStatusChangeMessageMarketStatesGroups

def encode (message : MarketStatusChangeMessageMarketStatesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketStatusChangeMessageMarketStatesGroup.val.length)
    ++ (encodeMany MarketStatusChangeMessageMarketStatesGroup.encode message.marketStatusChangeMessageMarketStatesGroup.val))

def decode (bytes : List UInt8) : Option (MarketStatusChangeMessageMarketStatesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (marketStatusChangeMessageMarketStatesGroup_, bytes) ← decodeMany MarketStatusChangeMessageMarketStatesGroup.decode numInGroup.toNat bytes
  if fits_marketStatusChangeMessageMarketStatesGroup : marketStatusChangeMessageMarketStatesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, marketStatusChangeMessageMarketStatesGroup := ⟨marketStatusChangeMessageMarketStatesGroup_, fits_marketStatusChangeMessageMarketStatesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketStatusChangeMessageMarketStatesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketStatusChangeMessageMarketStatesGroups) : (encode message).length ≤ 8417 := by
  have bound_marketStatusChangeMessageMarketStatesGroup := message.marketStatusChangeMessageMarketStatesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketStatusChangeMessageMarketStatesGroup.encode 33 MarketStatusChangeMessageMarketStatesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketStatusChangeMessageMarketStatesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketStatusChangeMessageMarketStatesGroup.encode MarketStatusChangeMessageMarketStatesGroup.decode MarketStatusChangeMessageMarketStatesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketStatusChangeMessageMarketStatesGroup.length_lt]
  rfl

end MarketStatusChangeMessageMarketStatesGroups

/-- Market Status Change Message -/
structure MarketStatusChangeMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  marketStatusChangeMessageMarketStatesGroups : MarketStatusChangeMessageMarketStatesGroups
  deriving DecidableEq, Repr

namespace MarketStatusChangeMessage

def encode (message : MarketStatusChangeMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (MarketStatusChangeMessageMarketStatesGroups.encode message.marketStatusChangeMessageMarketStatesGroups)))

def decode (bytes : List UInt8) : Option (MarketStatusChangeMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (marketStatusChangeMessageMarketStatesGroups, bytes) ← MarketStatusChangeMessageMarketStatesGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, marketStatusChangeMessageMarketStatesGroups }, bytes)

theorem encode_length_pos (message : MarketStatusChangeMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketStatusChangeMessage) : (encode message).length ≤ 8427 := by
  have bound_marketStatusChangeMessageMarketStatesGroups := MarketStatusChangeMessageMarketStatesGroups.encode_length_le message.marketStatusChangeMessageMarketStatesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketStatusChangeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [MarketStatusChangeMessageMarketStatesGroups.decode_encode, some_bind]
  rfl

end MarketStatusChangeMessage

/-- Timetable Message Timetables Group: 15 bytes -/
structure TimetableMessageTimetablesGroup where
  phaseTime : BitVec 64
  phaseId : BitVec 8
  phaseQualifier : BitVec 16
  tradingPeriod : BitVec 8
  orderEntryQualifier : BitVec 8
  session : BitVec 8
  scheduledEvent : BitVec 8
  deriving DecidableEq, Repr

namespace TimetableMessageTimetablesGroup

def encode (message : TimetableMessageTimetablesGroup) : List UInt8 :=
  encodeUIntLE 8 message.phaseTime
    ++ (encodeUInt 1 message.phaseId
    ++ (encodeUIntLE 2 message.phaseQualifier
    ++ (encodeUInt 1 message.tradingPeriod
    ++ (encodeUInt 1 message.orderEntryQualifier
    ++ (encodeUInt 1 message.session
    ++ (encodeUInt 1 message.scheduledEvent))))))

def decode (bytes : List UInt8) : Option (TimetableMessageTimetablesGroup × List UInt8) := do
  let (phaseTime, bytes) ← decodeUIntLE 8 bytes
  let (phaseId, bytes) ← decodeUInt 1 bytes
  let (phaseQualifier, bytes) ← decodeUIntLE 2 bytes
  let (tradingPeriod, bytes) ← decodeUInt 1 bytes
  let (orderEntryQualifier, bytes) ← decodeUInt 1 bytes
  let (session, bytes) ← decodeUInt 1 bytes
  let (scheduledEvent, bytes) ← decodeUInt 1 bytes
  pure ({ phaseTime, phaseId, phaseQualifier, tradingPeriod, orderEntryQualifier, session, scheduledEvent }, bytes)

@[simp] theorem encode_length (message : TimetableMessageTimetablesGroup) : (encode message).length = 15 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : TimetableMessageTimetablesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TimetableMessageTimetablesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end TimetableMessageTimetablesGroup

/-- Timetable Message Timetables Groups -/
structure TimetableMessageTimetablesGroups where
  blockLengthUint8 : BitVec 8
  timetableMessageTimetablesGroup : Bounded 1 TimetableMessageTimetablesGroup
  deriving DecidableEq, Repr

namespace TimetableMessageTimetablesGroups

def encode (message : TimetableMessageTimetablesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.timetableMessageTimetablesGroup.val.length)
    ++ (encodeMany TimetableMessageTimetablesGroup.encode message.timetableMessageTimetablesGroup.val))

def decode (bytes : List UInt8) : Option (TimetableMessageTimetablesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (timetableMessageTimetablesGroup_, bytes) ← decodeMany TimetableMessageTimetablesGroup.decode numInGroup.toNat bytes
  if fits_timetableMessageTimetablesGroup : timetableMessageTimetablesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, timetableMessageTimetablesGroup := ⟨timetableMessageTimetablesGroup_, fits_timetableMessageTimetablesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : TimetableMessageTimetablesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TimetableMessageTimetablesGroups) : (encode message).length ≤ 3827 := by
  have bound_timetableMessageTimetablesGroup := message.timetableMessageTimetablesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const TimetableMessageTimetablesGroup.encode 15 TimetableMessageTimetablesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : TimetableMessageTimetablesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 TimetableMessageTimetablesGroup.encode TimetableMessageTimetablesGroup.decode TimetableMessageTimetablesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.timetableMessageTimetablesGroup.length_lt]
  rfl

end TimetableMessageTimetablesGroups

/-- Timetable Message -/
structure TimetableMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emmOptional : BitVec 8
  patternId : BitVec 16
  symbolIndexOptional : BitVec 32
  timetableMessageTimetablesGroups : TimetableMessageTimetablesGroups
  deriving DecidableEq, Repr

namespace TimetableMessage

def encode (message : TimetableMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emmOptional
    ++ (encodeUIntLE 2 message.patternId
    ++ (encodeUIntLE 4 message.symbolIndexOptional
    ++ (TimetableMessageTimetablesGroups.encode message.timetableMessageTimetablesGroups)))))

def decode (bytes : List UInt8) : Option (TimetableMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emmOptional, bytes) ← decodeUInt 1 bytes
  let (patternId, bytes) ← decodeUIntLE 2 bytes
  let (symbolIndexOptional, bytes) ← decodeUIntLE 4 bytes
  let (timetableMessageTimetablesGroups, bytes) ← TimetableMessageTimetablesGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emmOptional, patternId, symbolIndexOptional, timetableMessageTimetablesGroups }, bytes)

theorem encode_length_pos (message : TimetableMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TimetableMessage) : (encode message).length ≤ 3843 := by
  have bound_timetableMessageTimetablesGroups := TimetableMessageTimetablesGroups.encode_length_le message.timetableMessageTimetablesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : TimetableMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [TimetableMessageTimetablesGroups.decode_encode, some_bind]
  rfl

end TimetableMessage

/-- Standing Data Message Em M Pattern Rep Group: 16 bytes -/
structure StandingDataMessageEmMPatternRepGroup where
  emm : BitVec 8
  patternId : BitVec 16
  tickSizeIndexId : BitVec 16
  marketModel : BitVec 8
  lotSizeOptional : BitVec 64
  instUnitExp : BitVec 8
  anonymous : BitVec 8
  deriving DecidableEq, Repr

namespace StandingDataMessageEmMPatternRepGroup

def encode (message : StandingDataMessageEmMPatternRepGroup) : List UInt8 :=
  encodeUInt 1 message.emm
    ++ (encodeUIntLE 2 message.patternId
    ++ (encodeUIntLE 2 message.tickSizeIndexId
    ++ (encodeUInt 1 message.marketModel
    ++ (encodeUIntLE 8 message.lotSizeOptional
    ++ (encodeUInt 1 message.instUnitExp
    ++ (encodeUInt 1 message.anonymous))))))

def decode (bytes : List UInt8) : Option (StandingDataMessageEmMPatternRepGroup × List UInt8) := do
  let (emm, bytes) ← decodeUInt 1 bytes
  let (patternId, bytes) ← decodeUIntLE 2 bytes
  let (tickSizeIndexId, bytes) ← decodeUIntLE 2 bytes
  let (marketModel, bytes) ← decodeUInt 1 bytes
  let (lotSizeOptional, bytes) ← decodeUIntLE 8 bytes
  let (instUnitExp, bytes) ← decodeUInt 1 bytes
  let (anonymous, bytes) ← decodeUInt 1 bytes
  pure ({ emm, patternId, tickSizeIndexId, marketModel, lotSizeOptional, instUnitExp, anonymous }, bytes)

@[simp] theorem encode_length (message : StandingDataMessageEmMPatternRepGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : StandingDataMessageEmMPatternRepGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StandingDataMessageEmMPatternRepGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StandingDataMessageEmMPatternRepGroup

/-- Standing Data Message Em M Pattern Rep Groups -/
structure StandingDataMessageEmMPatternRepGroups where
  blockLengthUint8 : BitVec 8
  standingDataMessageEmMPatternRepGroup : Bounded 1 StandingDataMessageEmMPatternRepGroup
  deriving DecidableEq, Repr

namespace StandingDataMessageEmMPatternRepGroups

def encode (message : StandingDataMessageEmMPatternRepGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.standingDataMessageEmMPatternRepGroup.val.length)
    ++ (encodeMany StandingDataMessageEmMPatternRepGroup.encode message.standingDataMessageEmMPatternRepGroup.val))

def decode (bytes : List UInt8) : Option (StandingDataMessageEmMPatternRepGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (standingDataMessageEmMPatternRepGroup_, bytes) ← decodeMany StandingDataMessageEmMPatternRepGroup.decode numInGroup.toNat bytes
  if fits_standingDataMessageEmMPatternRepGroup : standingDataMessageEmMPatternRepGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, standingDataMessageEmMPatternRepGroup := ⟨standingDataMessageEmMPatternRepGroup_, fits_standingDataMessageEmMPatternRepGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : StandingDataMessageEmMPatternRepGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StandingDataMessageEmMPatternRepGroups) : (encode message).length ≤ 4082 := by
  have bound_standingDataMessageEmMPatternRepGroup := message.standingDataMessageEmMPatternRepGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const StandingDataMessageEmMPatternRepGroup.encode 16 StandingDataMessageEmMPatternRepGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : StandingDataMessageEmMPatternRepGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 StandingDataMessageEmMPatternRepGroup.encode StandingDataMessageEmMPatternRepGroup.decode StandingDataMessageEmMPatternRepGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.standingDataMessageEmMPatternRepGroup.length_lt]
  rfl

end StandingDataMessageEmMPatternRepGroups

/-- Standing Data Message -/
structure StandingDataMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  symbolIndex : BitVec 32
  optiqSegment : BitVec 8
  partitionId : BitVec 16
  fullInstrumentName : Alpha 102
  instrumentName : Alpha 18
  instrumentTradingCode : Alpha 15
  instrumentGroupCode : Alpha 2
  isinCode : Alpha 12
  priceDecimals : BitVec 8
  quantityDecimals : BitVec 8
  amountDecimals : BitVec 8
  ratioDecimals : BitVec 8
  cfi : Alpha 6
  instrumentEventDate : BitVec 16
  strikePrice : BitVec 64
  darkEligibility : BitVec 8
  darkLisThreshold : BitVec 64
  darkMinQuantity : BitVec 32
  dateOfLastTrade : BitVec 16
  depositaryList : Alpha 20
  mainDepositary : Alpha 5
  firstSettlementDate : BitVec 16
  guaranteeIndicator : BitVec 8
  icb : Alpha 16
  issuingCountry : Alpha 3
  lastAdjustedClosingPrice : BitVec 64
  lotSizeOptional : BitVec 64
  maturityDateOptional : Alpha 8
  maximumDecimalsInQuantity : BitVec 8
  mic : Alpha 4
  micList : Alpha 20
  countryOfExchangeOptional : Alpha 3
  mnemonic : Alpha 5
  underlyingMic : Alpha 4
  underlyingIsinCode : Alpha 12
  tradingCurrencyOptional : Alpha 3
  currencyCoefficient : BitVec 32
  tradingCurrencyIndicator : BitVec 8
  strikeCurrencyIndicator : BitVec 8
  numberInstrumentCirculating : BitVec 64
  parValue : BitVec 64
  quantityNotation : Alpha 3
  instUnitExp : BitVec 8
  settlementDelay : Alpha 2
  strikeCurrency : Alpha 3
  taxCode : BitVec 8
  typeOfCorporateEvent : Alpha 2
  typeOfMarketAdmission : TypeOfMarketAdmission
  repoIndicator : BitVec 8
  issuePrice : BitVec 64
  nominalCurrency : Alpha 3
  issuePriceDecimals : BitVec 8
  strikePriceDecimals : BitVec 8
  liquidInstrumentIndicator : BitVec 8
  marketOfReferenceMic : Alpha 4
  icbCode : Alpha 8
  thresholdLisPostTrade60mn : BitVec 64
  thresholdLisPostTrade120mn : BitVec 64
  thresholdLisPostTradeEod : BitVec 64
  longMnemonic : Alpha 6
  maxOrderAmountCall : BitVec 64
  maxOrderAmountContinuous : BitVec 64
  maxOrderQuantityCall : BitVec 64
  maxOrderQuantityContinuous : BitVec 64
  poolFactor : BitVec 32
  standingDataMessageEmMPatternRepGroups : StandingDataMessageEmMPatternRepGroups
  deriving DecidableEq, Repr

namespace StandingDataMessage

def encode (message : StandingDataMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUInt 1 message.optiqSegment
    ++ (encodeUIntLE 2 message.partitionId
    ++ (Alpha.encode message.fullInstrumentName
    ++ (Alpha.encode message.instrumentName
    ++ (Alpha.encode message.instrumentTradingCode
    ++ (Alpha.encode message.instrumentGroupCode
    ++ (Alpha.encode message.isinCode
    ++ (encodeUInt 1 message.priceDecimals
    ++ (encodeUInt 1 message.quantityDecimals
    ++ (encodeUInt 1 message.amountDecimals
    ++ (encodeUInt 1 message.ratioDecimals
    ++ (Alpha.encode message.cfi
    ++ (encodeUIntLE 2 message.instrumentEventDate
    ++ (encodeUIntLE 8 message.strikePrice
    ++ (encodeUInt 1 message.darkEligibility
    ++ (encodeUIntLE 8 message.darkLisThreshold
    ++ (encodeUIntLE 4 message.darkMinQuantity
    ++ (encodeUIntLE 2 message.dateOfLastTrade
    ++ (Alpha.encode message.depositaryList
    ++ (Alpha.encode message.mainDepositary
    ++ (encodeUIntLE 2 message.firstSettlementDate
    ++ (encodeUInt 1 message.guaranteeIndicator
    ++ (Alpha.encode message.icb
    ++ (Alpha.encode message.issuingCountry
    ++ (encodeUIntLE 8 message.lastAdjustedClosingPrice
    ++ (encodeUIntLE 8 message.lotSizeOptional
    ++ (Alpha.encode message.maturityDateOptional
    ++ (encodeUInt 1 message.maximumDecimalsInQuantity
    ++ (Alpha.encode message.mic
    ++ (Alpha.encode message.micList
    ++ (Alpha.encode message.countryOfExchangeOptional
    ++ (Alpha.encode message.mnemonic
    ++ (Alpha.encode message.underlyingMic
    ++ (Alpha.encode message.underlyingIsinCode
    ++ (Alpha.encode message.tradingCurrencyOptional
    ++ (encodeUIntLE 4 message.currencyCoefficient
    ++ (encodeUInt 1 message.tradingCurrencyIndicator
    ++ (encodeUInt 1 message.strikeCurrencyIndicator
    ++ (encodeUIntLE 8 message.numberInstrumentCirculating
    ++ (encodeUIntLE 8 message.parValue
    ++ (Alpha.encode message.quantityNotation
    ++ (encodeUInt 1 message.instUnitExp
    ++ (Alpha.encode message.settlementDelay
    ++ (Alpha.encode message.strikeCurrency
    ++ (encodeUInt 1 message.taxCode
    ++ (Alpha.encode message.typeOfCorporateEvent
    ++ (TypeOfMarketAdmission.encode message.typeOfMarketAdmission
    ++ (encodeUInt 1 message.repoIndicator
    ++ (encodeUIntLE 8 message.issuePrice
    ++ (Alpha.encode message.nominalCurrency
    ++ (encodeUInt 1 message.issuePriceDecimals
    ++ (encodeUInt 1 message.strikePriceDecimals
    ++ (encodeUInt 1 message.liquidInstrumentIndicator
    ++ (Alpha.encode message.marketOfReferenceMic
    ++ (Alpha.encode message.icbCode
    ++ (encodeUIntLE 8 message.thresholdLisPostTrade60mn
    ++ (encodeUIntLE 8 message.thresholdLisPostTrade120mn
    ++ (encodeUIntLE 8 message.thresholdLisPostTradeEod
    ++ (Alpha.encode message.longMnemonic
    ++ (encodeUIntLE 8 message.maxOrderAmountCall
    ++ (encodeUIntLE 8 message.maxOrderAmountContinuous
    ++ (encodeUIntLE 8 message.maxOrderQuantityCall
    ++ (encodeUIntLE 8 message.maxOrderQuantityContinuous
    ++ (encodeUIntLE 4 message.poolFactor
    ++ (StandingDataMessageEmMPatternRepGroups.encode message.standingDataMessageEmMPatternRepGroups)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (StandingDataMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (optiqSegment, bytes) ← decodeUInt 1 bytes
  let (partitionId, bytes) ← decodeUIntLE 2 bytes
  let (fullInstrumentName, bytes) ← Alpha.decode 102 bytes
  let (instrumentName, bytes) ← Alpha.decode 18 bytes
  let (instrumentTradingCode, bytes) ← Alpha.decode 15 bytes
  let (instrumentGroupCode, bytes) ← Alpha.decode 2 bytes
  let (isinCode, bytes) ← Alpha.decode 12 bytes
  let (priceDecimals, bytes) ← decodeUInt 1 bytes
  let (quantityDecimals, bytes) ← decodeUInt 1 bytes
  let (amountDecimals, bytes) ← decodeUInt 1 bytes
  let (ratioDecimals, bytes) ← decodeUInt 1 bytes
  let (cfi, bytes) ← Alpha.decode 6 bytes
  let (instrumentEventDate, bytes) ← decodeUIntLE 2 bytes
  let (strikePrice, bytes) ← decodeUIntLE 8 bytes
  let (darkEligibility, bytes) ← decodeUInt 1 bytes
  let (darkLisThreshold, bytes) ← decodeUIntLE 8 bytes
  let (darkMinQuantity, bytes) ← decodeUIntLE 4 bytes
  let (dateOfLastTrade, bytes) ← decodeUIntLE 2 bytes
  let (depositaryList, bytes) ← Alpha.decode 20 bytes
  let (mainDepositary, bytes) ← Alpha.decode 5 bytes
  let (firstSettlementDate, bytes) ← decodeUIntLE 2 bytes
  let (guaranteeIndicator, bytes) ← decodeUInt 1 bytes
  let (icb, bytes) ← Alpha.decode 16 bytes
  let (issuingCountry, bytes) ← Alpha.decode 3 bytes
  let (lastAdjustedClosingPrice, bytes) ← decodeUIntLE 8 bytes
  let (lotSizeOptional, bytes) ← decodeUIntLE 8 bytes
  let (maturityDateOptional, bytes) ← Alpha.decode 8 bytes
  let (maximumDecimalsInQuantity, bytes) ← decodeUInt 1 bytes
  let (mic, bytes) ← Alpha.decode 4 bytes
  let (micList, bytes) ← Alpha.decode 20 bytes
  let (countryOfExchangeOptional, bytes) ← Alpha.decode 3 bytes
  let (mnemonic, bytes) ← Alpha.decode 5 bytes
  let (underlyingMic, bytes) ← Alpha.decode 4 bytes
  let (underlyingIsinCode, bytes) ← Alpha.decode 12 bytes
  let (tradingCurrencyOptional, bytes) ← Alpha.decode 3 bytes
  let (currencyCoefficient, bytes) ← decodeUIntLE 4 bytes
  let (tradingCurrencyIndicator, bytes) ← decodeUInt 1 bytes
  let (strikeCurrencyIndicator, bytes) ← decodeUInt 1 bytes
  let (numberInstrumentCirculating, bytes) ← decodeUIntLE 8 bytes
  let (parValue, bytes) ← decodeUIntLE 8 bytes
  let (quantityNotation, bytes) ← Alpha.decode 3 bytes
  let (instUnitExp, bytes) ← decodeUInt 1 bytes
  let (settlementDelay, bytes) ← Alpha.decode 2 bytes
  let (strikeCurrency, bytes) ← Alpha.decode 3 bytes
  let (taxCode, bytes) ← decodeUInt 1 bytes
  let (typeOfCorporateEvent, bytes) ← Alpha.decode 2 bytes
  let (typeOfMarketAdmission, bytes) ← TypeOfMarketAdmission.decode bytes
  let (repoIndicator, bytes) ← decodeUInt 1 bytes
  let (issuePrice, bytes) ← decodeUIntLE 8 bytes
  let (nominalCurrency, bytes) ← Alpha.decode 3 bytes
  let (issuePriceDecimals, bytes) ← decodeUInt 1 bytes
  let (strikePriceDecimals, bytes) ← decodeUInt 1 bytes
  let (liquidInstrumentIndicator, bytes) ← decodeUInt 1 bytes
  let (marketOfReferenceMic, bytes) ← Alpha.decode 4 bytes
  let (icbCode, bytes) ← Alpha.decode 8 bytes
  let (thresholdLisPostTrade60mn, bytes) ← decodeUIntLE 8 bytes
  let (thresholdLisPostTrade120mn, bytes) ← decodeUIntLE 8 bytes
  let (thresholdLisPostTradeEod, bytes) ← decodeUIntLE 8 bytes
  let (longMnemonic, bytes) ← Alpha.decode 6 bytes
  let (maxOrderAmountCall, bytes) ← decodeUIntLE 8 bytes
  let (maxOrderAmountContinuous, bytes) ← decodeUIntLE 8 bytes
  let (maxOrderQuantityCall, bytes) ← decodeUIntLE 8 bytes
  let (maxOrderQuantityContinuous, bytes) ← decodeUIntLE 8 bytes
  let (poolFactor, bytes) ← decodeUIntLE 4 bytes
  let (standingDataMessageEmMPatternRepGroups, bytes) ← StandingDataMessageEmMPatternRepGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, symbolIndex, optiqSegment, partitionId, fullInstrumentName, instrumentName, instrumentTradingCode, instrumentGroupCode, isinCode, priceDecimals, quantityDecimals, amountDecimals, ratioDecimals, cfi, instrumentEventDate, strikePrice, darkEligibility, darkLisThreshold, darkMinQuantity, dateOfLastTrade, depositaryList, mainDepositary, firstSettlementDate, guaranteeIndicator, icb, issuingCountry, lastAdjustedClosingPrice, lotSizeOptional, maturityDateOptional, maximumDecimalsInQuantity, mic, micList, countryOfExchangeOptional, mnemonic, underlyingMic, underlyingIsinCode, tradingCurrencyOptional, currencyCoefficient, tradingCurrencyIndicator, strikeCurrencyIndicator, numberInstrumentCirculating, parValue, quantityNotation, instUnitExp, settlementDelay, strikeCurrency, taxCode, typeOfCorporateEvent, typeOfMarketAdmission, repoIndicator, issuePrice, nominalCurrency, issuePriceDecimals, strikePriceDecimals, liquidInstrumentIndicator, marketOfReferenceMic, icbCode, thresholdLisPostTrade60mn, thresholdLisPostTrade120mn, thresholdLisPostTradeEod, longMnemonic, maxOrderAmountCall, maxOrderAmountContinuous, maxOrderQuantityCall, maxOrderQuantityContinuous, poolFactor, standingDataMessageEmMPatternRepGroups }, bytes)

theorem encode_length_pos (message : StandingDataMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StandingDataMessage) : (encode message).length ≤ 4533 := by
  have bound_standingDataMessageEmMPatternRepGroups := StandingDataMessageEmMPatternRepGroups.encode_length_le message.standingDataMessageEmMPatternRepGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, TypeOfMarketAdmission.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : StandingDataMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TypeOfMarketAdmission.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [StandingDataMessageEmMPatternRepGroups.decode_encode, some_bind]
  rfl

end StandingDataMessage

/-- Real Time Index Message: 50 bytes -/
structure RealTimeIndexMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  symbolIndex : BitVec 32
  indexLevel : BitVec 64
  pctgOfCapitalization : BitVec 64
  prctVarfromPrevClose : BitVec 64
  numTradedInstruments : BitVec 16
  indexLevelType : BitVec 8
  indexPriceCode : BitVec 8
  deriving DecidableEq, Repr

namespace RealTimeIndexMessage

def encode (message : RealTimeIndexMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 8 message.indexLevel
    ++ (encodeUIntLE 8 message.pctgOfCapitalization
    ++ (encodeUIntLE 8 message.prctVarfromPrevClose
    ++ (encodeUIntLE 2 message.numTradedInstruments
    ++ (encodeUInt 1 message.indexLevelType
    ++ (encodeUInt 1 message.indexPriceCode))))))))))

def decode (bytes : List UInt8) : Option (RealTimeIndexMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (indexLevel, bytes) ← decodeUIntLE 8 bytes
  let (pctgOfCapitalization, bytes) ← decodeUIntLE 8 bytes
  let (prctVarfromPrevClose, bytes) ← decodeUIntLE 8 bytes
  let (numTradedInstruments, bytes) ← decodeUIntLE 2 bytes
  let (indexLevelType, bytes) ← decodeUInt 1 bytes
  let (indexPriceCode, bytes) ← decodeUInt 1 bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, symbolIndex, indexLevel, pctgOfCapitalization, prctVarfromPrevClose, numTradedInstruments, indexLevelType, indexPriceCode }, bytes)

@[simp] theorem encode_length (message : RealTimeIndexMessage) : (encode message).length = 50 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : RealTimeIndexMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RealTimeIndexMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end RealTimeIndexMessage

/-- Statistics Message New Stats Group: 9 bytes -/
structure StatisticsMessageNewStatsGroup where
  statsUpdateType : BitVec 8
  statsUpdateValue : BitVec 64
  deriving DecidableEq, Repr

namespace StatisticsMessageNewStatsGroup

def encode (message : StatisticsMessageNewStatsGroup) : List UInt8 :=
  encodeUInt 1 message.statsUpdateType
    ++ (encodeUIntLE 8 message.statsUpdateValue)

def decode (bytes : List UInt8) : Option (StatisticsMessageNewStatsGroup × List UInt8) := do
  let (statsUpdateType, bytes) ← decodeUInt 1 bytes
  let (statsUpdateValue, bytes) ← decodeUIntLE 8 bytes
  pure ({ statsUpdateType, statsUpdateValue }, bytes)

@[simp] theorem encode_length (message : StatisticsMessageNewStatsGroup) : (encode message).length = 9 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : StatisticsMessageNewStatsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StatisticsMessageNewStatsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end StatisticsMessageNewStatsGroup

/-- Statistics Message New Stats Groups -/
structure StatisticsMessageNewStatsGroups where
  blockLengthUint8 : BitVec 8
  statisticsMessageNewStatsGroup : Bounded 1 StatisticsMessageNewStatsGroup
  deriving DecidableEq, Repr

namespace StatisticsMessageNewStatsGroups

def encode (message : StatisticsMessageNewStatsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.statisticsMessageNewStatsGroup.val.length)
    ++ (encodeMany StatisticsMessageNewStatsGroup.encode message.statisticsMessageNewStatsGroup.val))

def decode (bytes : List UInt8) : Option (StatisticsMessageNewStatsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (statisticsMessageNewStatsGroup_, bytes) ← decodeMany StatisticsMessageNewStatsGroup.decode numInGroup.toNat bytes
  if fits_statisticsMessageNewStatsGroup : statisticsMessageNewStatsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, statisticsMessageNewStatsGroup := ⟨statisticsMessageNewStatsGroup_, fits_statisticsMessageNewStatsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : StatisticsMessageNewStatsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StatisticsMessageNewStatsGroups) : (encode message).length ≤ 2297 := by
  have bound_statisticsMessageNewStatsGroup := message.statisticsMessageNewStatsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const StatisticsMessageNewStatsGroup.encode 9 StatisticsMessageNewStatsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : StatisticsMessageNewStatsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 StatisticsMessageNewStatsGroup.encode StatisticsMessageNewStatsGroup.decode StatisticsMessageNewStatsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.statisticsMessageNewStatsGroup.length_lt]
  rfl

end StatisticsMessageNewStatsGroups

/-- Statistics Message -/
structure StatisticsMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  symbolIndex : BitVec 32
  statisticsMessageNewStatsGroups : StatisticsMessageNewStatsGroups
  deriving DecidableEq, Repr

namespace StatisticsMessage

def encode (message : StatisticsMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (StatisticsMessageNewStatsGroups.encode message.statisticsMessageNewStatsGroups)))

def decode (bytes : List UInt8) : Option (StatisticsMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (statisticsMessageNewStatsGroups, bytes) ← StatisticsMessageNewStatsGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, symbolIndex, statisticsMessageNewStatsGroups }, bytes)

theorem encode_length_pos (message : StatisticsMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StatisticsMessage) : (encode message).length ≤ 2310 := by
  have bound_statisticsMessageNewStatsGroups := StatisticsMessageNewStatsGroups.encode_length_le message.statisticsMessageNewStatsGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : StatisticsMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [StatisticsMessageNewStatsGroups.decode_encode, some_bind]
  rfl

end StatisticsMessage

/-- Index Summary Message: 126 bytes -/
structure IndexSummaryMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  symbolIndex : BitVec 32
  openingLevel : BitVec 64
  openingTime : BitVec 64
  confirmedReferenceLevel : BitVec 64
  confirmedReferenceTime : BitVec 64
  closingReferenceLevel : BitVec 64
  closingReferenceTime : BitVec 64
  prctVarfromPrevClose : BitVec 64
  highLevel : BitVec 64
  highTime : BitVec 64
  lowLevel : BitVec 64
  lowTime : BitVec 64
  liquidationLevel : BitVec 64
  liquidationTime : BitVec 64
  deriving DecidableEq, Repr

namespace IndexSummaryMessage

def encode (message : IndexSummaryMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 8 message.openingLevel
    ++ (encodeUIntLE 8 message.openingTime
    ++ (encodeUIntLE 8 message.confirmedReferenceLevel
    ++ (encodeUIntLE 8 message.confirmedReferenceTime
    ++ (encodeUIntLE 8 message.closingReferenceLevel
    ++ (encodeUIntLE 8 message.closingReferenceTime
    ++ (encodeUIntLE 8 message.prctVarfromPrevClose
    ++ (encodeUIntLE 8 message.highLevel
    ++ (encodeUIntLE 8 message.highTime
    ++ (encodeUIntLE 8 message.lowLevel
    ++ (encodeUIntLE 8 message.lowTime
    ++ (encodeUIntLE 8 message.liquidationLevel
    ++ (encodeUIntLE 8 message.liquidationTime)))))))))))))))))

def decode (bytes : List UInt8) : Option (IndexSummaryMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (openingLevel, bytes) ← decodeUIntLE 8 bytes
  let (openingTime, bytes) ← decodeUIntLE 8 bytes
  let (confirmedReferenceLevel, bytes) ← decodeUIntLE 8 bytes
  let (confirmedReferenceTime, bytes) ← decodeUIntLE 8 bytes
  let (closingReferenceLevel, bytes) ← decodeUIntLE 8 bytes
  let (closingReferenceTime, bytes) ← decodeUIntLE 8 bytes
  let (prctVarfromPrevClose, bytes) ← decodeUIntLE 8 bytes
  let (highLevel, bytes) ← decodeUIntLE 8 bytes
  let (highTime, bytes) ← decodeUIntLE 8 bytes
  let (lowLevel, bytes) ← decodeUIntLE 8 bytes
  let (lowTime, bytes) ← decodeUIntLE 8 bytes
  let (liquidationLevel, bytes) ← decodeUIntLE 8 bytes
  let (liquidationTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, symbolIndex, openingLevel, openingTime, confirmedReferenceLevel, confirmedReferenceTime, closingReferenceLevel, closingReferenceTime, prctVarfromPrevClose, highLevel, highTime, lowLevel, lowTime, liquidationLevel, liquidationTime }, bytes)

@[simp] theorem encode_length (message : IndexSummaryMessage) : (encode message).length = 126 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : IndexSummaryMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndexSummaryMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end IndexSummaryMessage

/-- Strategy Standing Data Message Strategy Standing Datarep 1 Group: 17 bytes -/
structure StrategyStandingDataMessageStrategyStandingDatarep1Group where
  legSymbolIndex : BitVec 32
  legPrice : BitVec 64
  legRatio : BitVec 32
  legBuySell : LegBuySell
  deriving DecidableEq, Repr

namespace StrategyStandingDataMessageStrategyStandingDatarep1Group

def encode (message : StrategyStandingDataMessageStrategyStandingDatarep1Group) : List UInt8 :=
  encodeUIntLE 4 message.legSymbolIndex
    ++ (encodeUIntLE 8 message.legPrice
    ++ (encodeUIntLE 4 message.legRatio
    ++ (LegBuySell.encode message.legBuySell)))

def decode (bytes : List UInt8) : Option (StrategyStandingDataMessageStrategyStandingDatarep1Group × List UInt8) := do
  let (legSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (legPrice, bytes) ← decodeUIntLE 8 bytes
  let (legRatio, bytes) ← decodeUIntLE 4 bytes
  let (legBuySell, bytes) ← LegBuySell.decode bytes
  pure ({ legSymbolIndex, legPrice, legRatio, legBuySell }, bytes)

@[simp] theorem encode_length (message : StrategyStandingDataMessageStrategyStandingDatarep1Group) : (encode message).length = 17 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, LegBuySell.encode_length]

theorem encode_length_pos (message : StrategyStandingDataMessageStrategyStandingDatarep1Group) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StrategyStandingDataMessageStrategyStandingDatarep1Group) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [LegBuySell.decode_encode, some_bind]
  rfl

end StrategyStandingDataMessageStrategyStandingDatarep1Group

/-- Strategy Standing Data Message Strategy Standing Datarep 1 Groups -/
structure StrategyStandingDataMessageStrategyStandingDatarep1Groups where
  blockLengthUint8 : BitVec 8
  strategyStandingDataMessageStrategyStandingDatarep1Group : Bounded 1 StrategyStandingDataMessageStrategyStandingDatarep1Group
  deriving DecidableEq, Repr

namespace StrategyStandingDataMessageStrategyStandingDatarep1Groups

def encode (message : StrategyStandingDataMessageStrategyStandingDatarep1Groups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.strategyStandingDataMessageStrategyStandingDatarep1Group.val.length)
    ++ (encodeMany StrategyStandingDataMessageStrategyStandingDatarep1Group.encode message.strategyStandingDataMessageStrategyStandingDatarep1Group.val))

def decode (bytes : List UInt8) : Option (StrategyStandingDataMessageStrategyStandingDatarep1Groups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (strategyStandingDataMessageStrategyStandingDatarep1Group_, bytes) ← decodeMany StrategyStandingDataMessageStrategyStandingDatarep1Group.decode numInGroup.toNat bytes
  if fits_strategyStandingDataMessageStrategyStandingDatarep1Group : strategyStandingDataMessageStrategyStandingDatarep1Group_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, strategyStandingDataMessageStrategyStandingDatarep1Group := ⟨strategyStandingDataMessageStrategyStandingDatarep1Group_, fits_strategyStandingDataMessageStrategyStandingDatarep1Group⟩ }, bytes)
  else none

theorem encode_length_pos (message : StrategyStandingDataMessageStrategyStandingDatarep1Groups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StrategyStandingDataMessageStrategyStandingDatarep1Groups) : (encode message).length ≤ 4337 := by
  have bound_strategyStandingDataMessageStrategyStandingDatarep1Group := message.strategyStandingDataMessageStrategyStandingDatarep1Group.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const StrategyStandingDataMessageStrategyStandingDatarep1Group.encode 17 StrategyStandingDataMessageStrategyStandingDatarep1Group.encode_length]
  omega

@[simp] theorem decode_encode (message : StrategyStandingDataMessageStrategyStandingDatarep1Groups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 StrategyStandingDataMessageStrategyStandingDatarep1Group.encode StrategyStandingDataMessageStrategyStandingDatarep1Group.decode StrategyStandingDataMessageStrategyStandingDatarep1Group.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.strategyStandingDataMessageStrategyStandingDatarep1Group.length_lt]
  rfl

end StrategyStandingDataMessageStrategyStandingDatarep1Groups

/-- Strategy Standing Data Message -/
structure StrategyStandingDataMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  symbolIndex : BitVec 32
  derivativesInstrumentTradingCode : Alpha 18
  exchangeCode : ExchangeCode
  maturityDate : Alpha 8
  strategyCode : StrategyCode
  contractSymbolIndex : BitVec 32
  cfiOptional : Alpha 6
  strategyStandingDataMessageStrategyStandingDatarep1Groups : StrategyStandingDataMessageStrategyStandingDatarep1Groups
  deriving DecidableEq, Repr

namespace StrategyStandingDataMessage

def encode (message : StrategyStandingDataMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (Alpha.encode message.derivativesInstrumentTradingCode
    ++ (ExchangeCode.encode message.exchangeCode
    ++ (Alpha.encode message.maturityDate
    ++ (StrategyCode.encode message.strategyCode
    ++ (encodeUIntLE 4 message.contractSymbolIndex
    ++ (Alpha.encode message.cfiOptional
    ++ (StrategyStandingDataMessageStrategyStandingDatarep1Groups.encode message.strategyStandingDataMessageStrategyStandingDatarep1Groups))))))))))

def decode (bytes : List UInt8) : Option (StrategyStandingDataMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (derivativesInstrumentTradingCode, bytes) ← Alpha.decode 18 bytes
  let (exchangeCode, bytes) ← ExchangeCode.decode bytes
  let (maturityDate, bytes) ← Alpha.decode 8 bytes
  let (strategyCode, bytes) ← StrategyCode.decode bytes
  let (contractSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (cfiOptional, bytes) ← Alpha.decode 6 bytes
  let (strategyStandingDataMessageStrategyStandingDatarep1Groups, bytes) ← StrategyStandingDataMessageStrategyStandingDatarep1Groups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, symbolIndex, derivativesInstrumentTradingCode, exchangeCode, maturityDate, strategyCode, contractSymbolIndex, cfiOptional, strategyStandingDataMessageStrategyStandingDatarep1Groups }, bytes)

theorem encode_length_pos (message : StrategyStandingDataMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : StrategyStandingDataMessage) : (encode message).length ≤ 4389 := by
  have bound_strategyStandingDataMessageStrategyStandingDatarep1Groups := StrategyStandingDataMessageStrategyStandingDatarep1Groups.encode_length_le message.strategyStandingDataMessageStrategyStandingDatarep1Groups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, ExchangeCode.encode_length, StrategyCode.encode_length]
  omega

@[simp] theorem decode_encode (message : StrategyStandingDataMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExchangeCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, StrategyCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [StrategyStandingDataMessageStrategyStandingDatarep1Groups.decode_encode, some_bind]
  rfl

end StrategyStandingDataMessage

/-- Contract Standing Data Message Contract Em M Properties Group: 27 bytes -/
structure ContractStandingDataMessageContractEmMPropertiesGroup where
  emmOptional : BitVec 8
  tickSizeIndexId : BitVec 16
  patternId : BitVec 16
  lotSizeOptional : BitVec 64
  strategyAuthorized : BitVec 64
  dynamicCollarLogic : BitVec 8
  collarMaxUnhaltNb : BitVec 8
  collarUnhaltDelay : BitVec 32
  deriving DecidableEq, Repr

namespace ContractStandingDataMessageContractEmMPropertiesGroup

def encode (message : ContractStandingDataMessageContractEmMPropertiesGroup) : List UInt8 :=
  encodeUInt 1 message.emmOptional
    ++ (encodeUIntLE 2 message.tickSizeIndexId
    ++ (encodeUIntLE 2 message.patternId
    ++ (encodeUIntLE 8 message.lotSizeOptional
    ++ (encodeUIntLE 8 message.strategyAuthorized
    ++ (encodeUInt 1 message.dynamicCollarLogic
    ++ (encodeUInt 1 message.collarMaxUnhaltNb
    ++ (encodeUIntLE 4 message.collarUnhaltDelay)))))))

def decode (bytes : List UInt8) : Option (ContractStandingDataMessageContractEmMPropertiesGroup × List UInt8) := do
  let (emmOptional, bytes) ← decodeUInt 1 bytes
  let (tickSizeIndexId, bytes) ← decodeUIntLE 2 bytes
  let (patternId, bytes) ← decodeUIntLE 2 bytes
  let (lotSizeOptional, bytes) ← decodeUIntLE 8 bytes
  let (strategyAuthorized, bytes) ← decodeUIntLE 8 bytes
  let (dynamicCollarLogic, bytes) ← decodeUInt 1 bytes
  let (collarMaxUnhaltNb, bytes) ← decodeUInt 1 bytes
  let (collarUnhaltDelay, bytes) ← decodeUIntLE 4 bytes
  pure ({ emmOptional, tickSizeIndexId, patternId, lotSizeOptional, strategyAuthorized, dynamicCollarLogic, collarMaxUnhaltNb, collarUnhaltDelay }, bytes)

@[simp] theorem encode_length (message : ContractStandingDataMessageContractEmMPropertiesGroup) : (encode message).length = 27 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : ContractStandingDataMessageContractEmMPropertiesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ContractStandingDataMessageContractEmMPropertiesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ContractStandingDataMessageContractEmMPropertiesGroup

/-- Contract Standing Data Message Contract Em M Properties Groups -/
structure ContractStandingDataMessageContractEmMPropertiesGroups where
  blockLengthUint8 : BitVec 8
  contractStandingDataMessageContractEmMPropertiesGroup : Bounded 1 ContractStandingDataMessageContractEmMPropertiesGroup
  deriving DecidableEq, Repr

namespace ContractStandingDataMessageContractEmMPropertiesGroups

def encode (message : ContractStandingDataMessageContractEmMPropertiesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.contractStandingDataMessageContractEmMPropertiesGroup.val.length)
    ++ (encodeMany ContractStandingDataMessageContractEmMPropertiesGroup.encode message.contractStandingDataMessageContractEmMPropertiesGroup.val))

def decode (bytes : List UInt8) : Option (ContractStandingDataMessageContractEmMPropertiesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (contractStandingDataMessageContractEmMPropertiesGroup_, bytes) ← decodeMany ContractStandingDataMessageContractEmMPropertiesGroup.decode numInGroup.toNat bytes
  if fits_contractStandingDataMessageContractEmMPropertiesGroup : contractStandingDataMessageContractEmMPropertiesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, contractStandingDataMessageContractEmMPropertiesGroup := ⟨contractStandingDataMessageContractEmMPropertiesGroup_, fits_contractStandingDataMessageContractEmMPropertiesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : ContractStandingDataMessageContractEmMPropertiesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ContractStandingDataMessageContractEmMPropertiesGroups) : (encode message).length ≤ 6887 := by
  have bound_contractStandingDataMessageContractEmMPropertiesGroup := message.contractStandingDataMessageContractEmMPropertiesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const ContractStandingDataMessageContractEmMPropertiesGroup.encode 27 ContractStandingDataMessageContractEmMPropertiesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : ContractStandingDataMessageContractEmMPropertiesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 ContractStandingDataMessageContractEmMPropertiesGroup.encode ContractStandingDataMessageContractEmMPropertiesGroup.decode ContractStandingDataMessageContractEmMPropertiesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.contractStandingDataMessageContractEmMPropertiesGroup.length_lt]
  rfl

end ContractStandingDataMessageContractEmMPropertiesGroups

/-- Contract Standing Data Message -/
structure ContractStandingDataMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  symbolIndex : BitVec 32
  optiqSegment : BitVec 8
  partitionId : BitVec 16
  contractEventDate : BitVec 16
  exchangeCode : ExchangeCode
  exerStyle : BitVec 8
  contractName : Alpha 60
  contractType : ContractType
  underlyingType : UnderlyingType
  priceDecimalsOptional : BitVec 8
  quantityDecimals : BitVec 8
  amountDecimals : BitVec 8
  ratioDecimalsOptional : BitVec 8
  mainDepositary : Alpha 5
  mic : Alpha 4
  countryOfExchange : Alpha 3
  productCode : Alpha 4
  underlyingMic : Alpha 4
  underlyingIsinCode : Alpha 12
  underlyingExpiry : BitVec 32
  orderTypeRules : BitVec 16
  settlementMethod : Alpha 1
  tradingCurrency : Alpha 3
  strikePriceDecimalsRatio : BitVec 8
  mmProtections : BitVec 8
  contractTradingType : BitVec 8
  instUnitExp : BitVec 8
  underlyingSubtype : BitVec 8
  motherStockIsin : Alpha 12
  settlementTickSize : BitVec 64
  edspTickSize : BitVec 64
  underlyingSymbolIndex : BitVec 32
  tradingPolicy : BitVec 8
  referenceSpreadTableId : BitVec 16
  derivativesMarketModel : BitVec 8
  tradingUnit : BitVec 64
  referencePriceOriginInOpeningCall : BitVec 8
  referencePriceOriginInContinuous : BitVec 8
  referencePriceOriginInTradingInterruption : BitVec 8
  collarExpansionFactor : BitVec 8
  mifidiiLiquidFlag : BitVec 8
  pricingAlgorithm : BitVec 8
  lotMultiplier : BitVec 64
  contractStandingDataMessageContractEmMPropertiesGroups : ContractStandingDataMessageContractEmMPropertiesGroups
  deriving DecidableEq, Repr

namespace ContractStandingDataMessage

def encode (message : ContractStandingDataMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUInt 1 message.optiqSegment
    ++ (encodeUIntLE 2 message.partitionId
    ++ (encodeUIntLE 2 message.contractEventDate
    ++ (ExchangeCode.encode message.exchangeCode
    ++ (encodeUInt 1 message.exerStyle
    ++ (Alpha.encode message.contractName
    ++ (ContractType.encode message.contractType
    ++ (UnderlyingType.encode message.underlyingType
    ++ (encodeUInt 1 message.priceDecimalsOptional
    ++ (encodeUInt 1 message.quantityDecimals
    ++ (encodeUInt 1 message.amountDecimals
    ++ (encodeUInt 1 message.ratioDecimalsOptional
    ++ (Alpha.encode message.mainDepositary
    ++ (Alpha.encode message.mic
    ++ (Alpha.encode message.countryOfExchange
    ++ (Alpha.encode message.productCode
    ++ (Alpha.encode message.underlyingMic
    ++ (Alpha.encode message.underlyingIsinCode
    ++ (encodeUIntLE 4 message.underlyingExpiry
    ++ (encodeUIntLE 2 message.orderTypeRules
    ++ (Alpha.encode message.settlementMethod
    ++ (Alpha.encode message.tradingCurrency
    ++ (encodeUInt 1 message.strikePriceDecimalsRatio
    ++ (encodeUIntLE 1 message.mmProtections
    ++ (encodeUInt 1 message.contractTradingType
    ++ (encodeUInt 1 message.instUnitExp
    ++ (encodeUInt 1 message.underlyingSubtype
    ++ (Alpha.encode message.motherStockIsin
    ++ (encodeUIntLE 8 message.settlementTickSize
    ++ (encodeUIntLE 8 message.edspTickSize
    ++ (encodeUIntLE 4 message.underlyingSymbolIndex
    ++ (encodeUInt 1 message.tradingPolicy
    ++ (encodeUIntLE 2 message.referenceSpreadTableId
    ++ (encodeUInt 1 message.derivativesMarketModel
    ++ (encodeUIntLE 8 message.tradingUnit
    ++ (encodeUInt 1 message.referencePriceOriginInOpeningCall
    ++ (encodeUInt 1 message.referencePriceOriginInContinuous
    ++ (encodeUInt 1 message.referencePriceOriginInTradingInterruption
    ++ (encodeUInt 1 message.collarExpansionFactor
    ++ (encodeUInt 1 message.mifidiiLiquidFlag
    ++ (encodeUInt 1 message.pricingAlgorithm
    ++ (encodeUIntLE 8 message.lotMultiplier
    ++ (ContractStandingDataMessageContractEmMPropertiesGroups.encode message.contractStandingDataMessageContractEmMPropertiesGroups)))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (ContractStandingDataMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (optiqSegment, bytes) ← decodeUInt 1 bytes
  let (partitionId, bytes) ← decodeUIntLE 2 bytes
  let (contractEventDate, bytes) ← decodeUIntLE 2 bytes
  let (exchangeCode, bytes) ← ExchangeCode.decode bytes
  let (exerStyle, bytes) ← decodeUInt 1 bytes
  let (contractName, bytes) ← Alpha.decode 60 bytes
  let (contractType, bytes) ← ContractType.decode bytes
  let (underlyingType, bytes) ← UnderlyingType.decode bytes
  let (priceDecimalsOptional, bytes) ← decodeUInt 1 bytes
  let (quantityDecimals, bytes) ← decodeUInt 1 bytes
  let (amountDecimals, bytes) ← decodeUInt 1 bytes
  let (ratioDecimalsOptional, bytes) ← decodeUInt 1 bytes
  let (mainDepositary, bytes) ← Alpha.decode 5 bytes
  let (mic, bytes) ← Alpha.decode 4 bytes
  let (countryOfExchange, bytes) ← Alpha.decode 3 bytes
  let (productCode, bytes) ← Alpha.decode 4 bytes
  let (underlyingMic, bytes) ← Alpha.decode 4 bytes
  let (underlyingIsinCode, bytes) ← Alpha.decode 12 bytes
  let (underlyingExpiry, bytes) ← decodeUIntLE 4 bytes
  let (orderTypeRules, bytes) ← decodeUIntLE 2 bytes
  let (settlementMethod, bytes) ← Alpha.decode 1 bytes
  let (tradingCurrency, bytes) ← Alpha.decode 3 bytes
  let (strikePriceDecimalsRatio, bytes) ← decodeUInt 1 bytes
  let (mmProtections, bytes) ← decodeUIntLE 1 bytes
  let (contractTradingType, bytes) ← decodeUInt 1 bytes
  let (instUnitExp, bytes) ← decodeUInt 1 bytes
  let (underlyingSubtype, bytes) ← decodeUInt 1 bytes
  let (motherStockIsin, bytes) ← Alpha.decode 12 bytes
  let (settlementTickSize, bytes) ← decodeUIntLE 8 bytes
  let (edspTickSize, bytes) ← decodeUIntLE 8 bytes
  let (underlyingSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (tradingPolicy, bytes) ← decodeUInt 1 bytes
  let (referenceSpreadTableId, bytes) ← decodeUIntLE 2 bytes
  let (derivativesMarketModel, bytes) ← decodeUInt 1 bytes
  let (tradingUnit, bytes) ← decodeUIntLE 8 bytes
  let (referencePriceOriginInOpeningCall, bytes) ← decodeUInt 1 bytes
  let (referencePriceOriginInContinuous, bytes) ← decodeUInt 1 bytes
  let (referencePriceOriginInTradingInterruption, bytes) ← decodeUInt 1 bytes
  let (collarExpansionFactor, bytes) ← decodeUInt 1 bytes
  let (mifidiiLiquidFlag, bytes) ← decodeUInt 1 bytes
  let (pricingAlgorithm, bytes) ← decodeUInt 1 bytes
  let (lotMultiplier, bytes) ← decodeUIntLE 8 bytes
  let (contractStandingDataMessageContractEmMPropertiesGroups, bytes) ← ContractStandingDataMessageContractEmMPropertiesGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, symbolIndex, optiqSegment, partitionId, contractEventDate, exchangeCode, exerStyle, contractName, contractType, underlyingType, priceDecimalsOptional, quantityDecimals, amountDecimals, ratioDecimalsOptional, mainDepositary, mic, countryOfExchange, productCode, underlyingMic, underlyingIsinCode, underlyingExpiry, orderTypeRules, settlementMethod, tradingCurrency, strikePriceDecimalsRatio, mmProtections, contractTradingType, instUnitExp, underlyingSubtype, motherStockIsin, settlementTickSize, edspTickSize, underlyingSymbolIndex, tradingPolicy, referenceSpreadTableId, derivativesMarketModel, tradingUnit, referencePriceOriginInOpeningCall, referencePriceOriginInContinuous, referencePriceOriginInTradingInterruption, collarExpansionFactor, mifidiiLiquidFlag, pricingAlgorithm, lotMultiplier, contractStandingDataMessageContractEmMPropertiesGroups }, bytes)

theorem encode_length_pos (message : ContractStandingDataMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ContractStandingDataMessage) : (encode message).length ≤ 7078 := by
  have bound_contractStandingDataMessageContractEmMPropertiesGroups := ContractStandingDataMessageContractEmMPropertiesGroups.encode_length_le message.contractStandingDataMessageContractEmMPropertiesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, ExchangeCode.encode_length, Alpha.encode_length, ContractType.encode_length, UnderlyingType.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : ContractStandingDataMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ExchangeCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ContractType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, UnderlyingType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [ContractStandingDataMessageContractEmMPropertiesGroups.decode_encode, some_bind]
  rfl

end ContractStandingDataMessage

/-- Outright Standing Data Message Outright Rep Group: 1 bytes -/
structure OutrightStandingDataMessageOutrightRepGroup where
  emm : BitVec 8
  deriving DecidableEq, Repr

namespace OutrightStandingDataMessageOutrightRepGroup

def encode (message : OutrightStandingDataMessageOutrightRepGroup) : List UInt8 :=
  encodeUInt 1 message.emm

def decode (bytes : List UInt8) : Option (OutrightStandingDataMessageOutrightRepGroup × List UInt8) := do
  let (emm, bytes) ← decodeUInt 1 bytes
  pure ({ emm }, bytes)

@[simp] theorem encode_length (message : OutrightStandingDataMessageOutrightRepGroup) : (encode message).length = 1 := by
  unfold encode
  simp only [encodeUInt_length]

theorem encode_length_pos (message : OutrightStandingDataMessageOutrightRepGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OutrightStandingDataMessageOutrightRepGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end OutrightStandingDataMessageOutrightRepGroup

/-- Outright Standing Data Message Outright Rep Groups -/
structure OutrightStandingDataMessageOutrightRepGroups where
  blockLengthUint8 : BitVec 8
  outrightStandingDataMessageOutrightRepGroup : Bounded 1 OutrightStandingDataMessageOutrightRepGroup
  deriving DecidableEq, Repr

namespace OutrightStandingDataMessageOutrightRepGroups

def encode (message : OutrightStandingDataMessageOutrightRepGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.outrightStandingDataMessageOutrightRepGroup.val.length)
    ++ (encodeMany OutrightStandingDataMessageOutrightRepGroup.encode message.outrightStandingDataMessageOutrightRepGroup.val))

def decode (bytes : List UInt8) : Option (OutrightStandingDataMessageOutrightRepGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (outrightStandingDataMessageOutrightRepGroup_, bytes) ← decodeMany OutrightStandingDataMessageOutrightRepGroup.decode numInGroup.toNat bytes
  if fits_outrightStandingDataMessageOutrightRepGroup : outrightStandingDataMessageOutrightRepGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, outrightStandingDataMessageOutrightRepGroup := ⟨outrightStandingDataMessageOutrightRepGroup_, fits_outrightStandingDataMessageOutrightRepGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : OutrightStandingDataMessageOutrightRepGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OutrightStandingDataMessageOutrightRepGroups) : (encode message).length ≤ 257 := by
  have bound_outrightStandingDataMessageOutrightRepGroup := message.outrightStandingDataMessageOutrightRepGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const OutrightStandingDataMessageOutrightRepGroup.encode 1 OutrightStandingDataMessageOutrightRepGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : OutrightStandingDataMessageOutrightRepGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 OutrightStandingDataMessageOutrightRepGroup.encode OutrightStandingDataMessageOutrightRepGroup.decode OutrightStandingDataMessageOutrightRepGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.outrightStandingDataMessageOutrightRepGroup.length_lt]
  rfl

end OutrightStandingDataMessageOutrightRepGroups

/-- Outright Standing Data Message -/
structure OutrightStandingDataMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  symbolIndex : BitVec 32
  contractSymbolIndex : BitVec 32
  instrumentEventDate : BitVec 16
  isinCode : Alpha 12
  cfiOptional : Alpha 6
  maturityDate : Alpha 8
  lotSize : BitVec 64
  strikePrice : BitVec 64
  lastTradingDate : BitVec 16
  daysToExpiry : BitVec 16
  derivativesInstrumentTradingCodeOptional : Alpha 18
  derivativesInstrumentType : BitVec 8
  expiryCycleType : BitVec 8
  underlyingDerivativesInstrumentTradingCode : Alpha 18
  underlyingSymbolIndex : BitVec 32
  tradingUnit : BitVec 64
  lotMultiplier : BitVec 64
  expirationDate : BitVec 16
  outrightStandingDataMessageOutrightRepGroups : OutrightStandingDataMessageOutrightRepGroups
  deriving DecidableEq, Repr

namespace OutrightStandingDataMessage

def encode (message : OutrightStandingDataMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUIntLE 4 message.symbolIndex
    ++ (encodeUIntLE 4 message.contractSymbolIndex
    ++ (encodeUIntLE 2 message.instrumentEventDate
    ++ (Alpha.encode message.isinCode
    ++ (Alpha.encode message.cfiOptional
    ++ (Alpha.encode message.maturityDate
    ++ (encodeUIntLE 8 message.lotSize
    ++ (encodeUIntLE 8 message.strikePrice
    ++ (encodeUIntLE 2 message.lastTradingDate
    ++ (encodeUIntLE 2 message.daysToExpiry
    ++ (Alpha.encode message.derivativesInstrumentTradingCodeOptional
    ++ (encodeUInt 1 message.derivativesInstrumentType
    ++ (encodeUInt 1 message.expiryCycleType
    ++ (Alpha.encode message.underlyingDerivativesInstrumentTradingCode
    ++ (encodeUIntLE 4 message.underlyingSymbolIndex
    ++ (encodeUIntLE 8 message.tradingUnit
    ++ (encodeUIntLE 8 message.lotMultiplier
    ++ (encodeUIntLE 2 message.expirationDate
    ++ (OutrightStandingDataMessageOutrightRepGroups.encode message.outrightStandingDataMessageOutrightRepGroups))))))))))))))))))))

def decode (bytes : List UInt8) : Option (OutrightStandingDataMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (symbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (contractSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (instrumentEventDate, bytes) ← decodeUIntLE 2 bytes
  let (isinCode, bytes) ← Alpha.decode 12 bytes
  let (cfiOptional, bytes) ← Alpha.decode 6 bytes
  let (maturityDate, bytes) ← Alpha.decode 8 bytes
  let (lotSize, bytes) ← decodeUIntLE 8 bytes
  let (strikePrice, bytes) ← decodeUIntLE 8 bytes
  let (lastTradingDate, bytes) ← decodeUIntLE 2 bytes
  let (daysToExpiry, bytes) ← decodeUIntLE 2 bytes
  let (derivativesInstrumentTradingCodeOptional, bytes) ← Alpha.decode 18 bytes
  let (derivativesInstrumentType, bytes) ← decodeUInt 1 bytes
  let (expiryCycleType, bytes) ← decodeUInt 1 bytes
  let (underlyingDerivativesInstrumentTradingCode, bytes) ← Alpha.decode 18 bytes
  let (underlyingSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (tradingUnit, bytes) ← decodeUIntLE 8 bytes
  let (lotMultiplier, bytes) ← decodeUIntLE 8 bytes
  let (expirationDate, bytes) ← decodeUIntLE 2 bytes
  let (outrightStandingDataMessageOutrightRepGroups, bytes) ← OutrightStandingDataMessageOutrightRepGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, symbolIndex, contractSymbolIndex, instrumentEventDate, isinCode, cfiOptional, maturityDate, lotSize, strikePrice, lastTradingDate, daysToExpiry, derivativesInstrumentTradingCodeOptional, derivativesInstrumentType, expiryCycleType, underlyingDerivativesInstrumentTradingCode, underlyingSymbolIndex, tradingUnit, lotMultiplier, expirationDate, outrightStandingDataMessageOutrightRepGroups }, bytes)

theorem encode_length_pos (message : OutrightStandingDataMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OutrightStandingDataMessage) : (encode message).length ≤ 382 := by
  have bound_outrightStandingDataMessageOutrightRepGroups := OutrightStandingDataMessageOutrightRepGroups.encode_length_le message.outrightStandingDataMessageOutrightRepGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]
  omega

@[simp] theorem decode_encode (message : OutrightStandingDataMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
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
  rw [OutrightStandingDataMessageOutrightRepGroups.decode_encode, some_bind]
  rfl

end OutrightStandingDataMessage

/-- Li S Package Structure Message Package Components Group: 24 bytes -/
structure LiSPackageStructureMessagePackageComponentsGroup where
  legSymbolIndex : BitVec 32
  legRatio : BitVec 32
  legLastPx : BitVec 64
  legLastQty : BitVec 64
  deriving DecidableEq, Repr

namespace LiSPackageStructureMessagePackageComponentsGroup

def encode (message : LiSPackageStructureMessagePackageComponentsGroup) : List UInt8 :=
  encodeUIntLE 4 message.legSymbolIndex
    ++ (encodeUIntLE 4 message.legRatio
    ++ (encodeUIntLE 8 message.legLastPx
    ++ (encodeUIntLE 8 message.legLastQty)))

def decode (bytes : List UInt8) : Option (LiSPackageStructureMessagePackageComponentsGroup × List UInt8) := do
  let (legSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (legRatio, bytes) ← decodeUIntLE 4 bytes
  let (legLastPx, bytes) ← decodeUIntLE 8 bytes
  let (legLastQty, bytes) ← decodeUIntLE 8 bytes
  pure ({ legSymbolIndex, legRatio, legLastPx, legLastQty }, bytes)

@[simp] theorem encode_length (message : LiSPackageStructureMessagePackageComponentsGroup) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : LiSPackageStructureMessagePackageComponentsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LiSPackageStructureMessagePackageComponentsGroup) (rest : List UInt8) :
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

end LiSPackageStructureMessagePackageComponentsGroup

/-- Li S Package Structure Message Package Components Groups -/
structure LiSPackageStructureMessagePackageComponentsGroups where
  blockLengthUint8 : BitVec 8
  liSPackageStructureMessagePackageComponentsGroup : Bounded 1 LiSPackageStructureMessagePackageComponentsGroup
  deriving DecidableEq, Repr

namespace LiSPackageStructureMessagePackageComponentsGroups

def encode (message : LiSPackageStructureMessagePackageComponentsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.liSPackageStructureMessagePackageComponentsGroup.val.length)
    ++ (encodeMany LiSPackageStructureMessagePackageComponentsGroup.encode message.liSPackageStructureMessagePackageComponentsGroup.val))

def decode (bytes : List UInt8) : Option (LiSPackageStructureMessagePackageComponentsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroup, bytes) ← decodeUInt 1 bytes
  let (liSPackageStructureMessagePackageComponentsGroup_, bytes) ← decodeMany LiSPackageStructureMessagePackageComponentsGroup.decode numInGroup.toNat bytes
  if fits_liSPackageStructureMessagePackageComponentsGroup : liSPackageStructureMessagePackageComponentsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, liSPackageStructureMessagePackageComponentsGroup := ⟨liSPackageStructureMessagePackageComponentsGroup_, fits_liSPackageStructureMessagePackageComponentsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : LiSPackageStructureMessagePackageComponentsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LiSPackageStructureMessagePackageComponentsGroups) : (encode message).length ≤ 6122 := by
  have bound_liSPackageStructureMessagePackageComponentsGroup := message.liSPackageStructureMessagePackageComponentsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const LiSPackageStructureMessagePackageComponentsGroup.encode 24 LiSPackageStructureMessagePackageComponentsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : LiSPackageStructureMessagePackageComponentsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 LiSPackageStructureMessagePackageComponentsGroup.encode LiSPackageStructureMessagePackageComponentsGroup.decode LiSPackageStructureMessagePackageComponentsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.liSPackageStructureMessagePackageComponentsGroup.length_lt]
  rfl

end LiSPackageStructureMessagePackageComponentsGroups

/-- Lis Package Structure Message -/
structure LisPackageStructureMessage where
  mdSeqNum : BitVec 64
  rebroadcastIndicator : BitVec 8
  emm : BitVec 8
  eventTime : BitVec 64
  contractSymbolIndex : BitVec 32
  mifidExecutionId : Alpha 52
  strategyCode : StrategyCode
  liSPackageStructureMessagePackageComponentsGroups : LiSPackageStructureMessagePackageComponentsGroups
  deriving DecidableEq, Repr

namespace LisPackageStructureMessage

def encode (message : LisPackageStructureMessage) : List UInt8 :=
  encodeUIntLE 8 message.mdSeqNum
    ++ (encodeUInt 1 message.rebroadcastIndicator
    ++ (encodeUInt 1 message.emm
    ++ (encodeUIntLE 8 message.eventTime
    ++ (encodeUIntLE 4 message.contractSymbolIndex
    ++ (Alpha.encode message.mifidExecutionId
    ++ (StrategyCode.encode message.strategyCode
    ++ (LiSPackageStructureMessagePackageComponentsGroups.encode message.liSPackageStructureMessagePackageComponentsGroups)))))))

def decode (bytes : List UInt8) : Option (LisPackageStructureMessage × List UInt8) := do
  let (mdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (rebroadcastIndicator, bytes) ← decodeUInt 1 bytes
  let (emm, bytes) ← decodeUInt 1 bytes
  let (eventTime, bytes) ← decodeUIntLE 8 bytes
  let (contractSymbolIndex, bytes) ← decodeUIntLE 4 bytes
  let (mifidExecutionId, bytes) ← Alpha.decode 52 bytes
  let (strategyCode, bytes) ← StrategyCode.decode bytes
  let (liSPackageStructureMessagePackageComponentsGroups, bytes) ← LiSPackageStructureMessagePackageComponentsGroups.decode bytes
  pure ({ mdSeqNum, rebroadcastIndicator, emm, eventTime, contractSymbolIndex, mifidExecutionId, strategyCode, liSPackageStructureMessagePackageComponentsGroups }, bytes)

theorem encode_length_pos (message : LisPackageStructureMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LisPackageStructureMessage) : (encode message).length ≤ 6197 := by
  have bound_liSPackageStructureMessagePackageComponentsGroups := LiSPackageStructureMessagePackageComponentsGroups.encode_length_le message.liSPackageStructureMessagePackageComponentsGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, StrategyCode.encode_length]
  omega

@[simp] theorem decode_encode (message : LisPackageStructureMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, StrategyCode.decode_encode, some_bind]
  dsimp only
  rw [LiSPackageStructureMessagePackageComponentsGroups.decode_encode, some_bind]
  rfl

end LisPackageStructureMessage

/-- Start Of Snapshot Message: 16 bytes -/
structure StartOfSnapshotMessage where
  lastMdSeqNum : BitVec 64
  snapshotTime : BitVec 64
  deriving DecidableEq, Repr

namespace StartOfSnapshotMessage

def encode (message : StartOfSnapshotMessage) : List UInt8 :=
  encodeUIntLE 8 message.lastMdSeqNum
    ++ (encodeUIntLE 8 message.snapshotTime)

def decode (bytes : List UInt8) : Option (StartOfSnapshotMessage × List UInt8) := do
  let (lastMdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (snapshotTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ lastMdSeqNum, snapshotTime }, bytes)

@[simp] theorem encode_length (message : StartOfSnapshotMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : StartOfSnapshotMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StartOfSnapshotMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end StartOfSnapshotMessage

/-- End Of Snapshot Message: 16 bytes -/
structure EndOfSnapshotMessage where
  lastMdSeqNum : BitVec 64
  snapshotTime : BitVec 64
  deriving DecidableEq, Repr

namespace EndOfSnapshotMessage

def encode (message : EndOfSnapshotMessage) : List UInt8 :=
  encodeUIntLE 8 message.lastMdSeqNum
    ++ (encodeUIntLE 8 message.snapshotTime)

def decode (bytes : List UInt8) : Option (EndOfSnapshotMessage × List UInt8) := do
  let (lastMdSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (snapshotTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ lastMdSeqNum, snapshotTime }, bytes)

@[simp] theorem encode_length (message : EndOfSnapshotMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : EndOfSnapshotMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EndOfSnapshotMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end EndOfSnapshotMessage

/-- Channels Configuration Message: 793 bytes -/
structure ChannelsConfigurationMessage where
  messageName : Alpha 255
  sessionTradingDay : BitVec 16
  kafkaTopicName : Alpha 20
  kafkaTopicContentLabel : Alpha 255
  dataSetFamily : Alpha 255
  environment : BitVec 8
  partitionNumber : BitVec 8
  optiqSegmentOptional : BitVec 8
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
    ++ (encodeUInt 1 message.optiqSegmentOptional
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
  let (optiqSegmentOptional, bytes) ← decodeUInt 1 bytes
  let (subsegment, bytes) ← decodeUInt 1 bytes
  let (channelType, bytes) ← decodeUInt 1 bytes
  let (emitterType, bytes) ← decodeUInt 1 bytes
  pure ({ messageName, sessionTradingDay, kafkaTopicName, kafkaTopicContentLabel, dataSetFamily, environment, partitionNumber, optiqSegmentOptional, subsegment, channelType, emitterType }, bytes)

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
  | startOfDayMessage (message : StartOfDayMessage) -- 1101
  | endOfDayMessage (message : EndOfDayMessage) -- 1102
  | healthStatusMessage (message : HealthStatusMessage) -- 1103
  | technicalNotificationMessage (message : TechnicalNotificationMessage) -- 1106
  | marketUpdateMessage (message : MarketUpdateMessage) -- 1001
  | priceUpdateMessage (message : PriceUpdateMessage) -- 1003
  | fullTradeInformationMessage (message : FullTradeInformationMessage) -- 1004
  | marketStatusChangeMessage (message : MarketStatusChangeMessage) -- 1005
  | timetableMessage (message : TimetableMessage) -- 1006
  | standingDataMessage (message : StandingDataMessage) -- 1007
  | realTimeIndexMessage (message : RealTimeIndexMessage) -- 1008
  | statisticsMessage (message : StatisticsMessage) -- 1009
  | indexSummaryMessage (message : IndexSummaryMessage) -- 1011
  | strategyStandingDataMessage (message : StrategyStandingDataMessage) -- 1012
  | contractStandingDataMessage (message : ContractStandingDataMessage) -- 1013
  | outrightStandingDataMessage (message : OutrightStandingDataMessage) -- 1014
  | lisPackageStructureMessage (message : LisPackageStructureMessage) -- 1016
  | startOfSnapshotMessage (message : StartOfSnapshotMessage) -- 2101
  | endOfSnapshotMessage (message : EndOfSnapshotMessage) -- 2102
  | channelsConfigurationMessage (message : ChannelsConfigurationMessage) -- 805
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .startOfDayMessage _ => 1101
  | .endOfDayMessage _ => 1102
  | .healthStatusMessage _ => 1103
  | .technicalNotificationMessage _ => 1106
  | .marketUpdateMessage _ => 1001
  | .priceUpdateMessage _ => 1003
  | .fullTradeInformationMessage _ => 1004
  | .marketStatusChangeMessage _ => 1005
  | .timetableMessage _ => 1006
  | .standingDataMessage _ => 1007
  | .realTimeIndexMessage _ => 1008
  | .statisticsMessage _ => 1009
  | .indexSummaryMessage _ => 1011
  | .strategyStandingDataMessage _ => 1012
  | .contractStandingDataMessage _ => 1013
  | .outrightStandingDataMessage _ => 1014
  | .lisPackageStructureMessage _ => 1016
  | .startOfSnapshotMessage _ => 2101
  | .endOfSnapshotMessage _ => 2102
  | .channelsConfigurationMessage _ => 805

def encode : Payload → List UInt8
  | .startOfDayMessage message => StartOfDayMessage.encode message
  | .endOfDayMessage message => EndOfDayMessage.encode message
  | .healthStatusMessage message => HealthStatusMessage.encode message
  | .technicalNotificationMessage message => TechnicalNotificationMessage.encode message
  | .marketUpdateMessage message => MarketUpdateMessage.encode message
  | .priceUpdateMessage message => PriceUpdateMessage.encode message
  | .fullTradeInformationMessage message => FullTradeInformationMessage.encode message
  | .marketStatusChangeMessage message => MarketStatusChangeMessage.encode message
  | .timetableMessage message => TimetableMessage.encode message
  | .standingDataMessage message => StandingDataMessage.encode message
  | .realTimeIndexMessage message => RealTimeIndexMessage.encode message
  | .statisticsMessage message => StatisticsMessage.encode message
  | .indexSummaryMessage message => IndexSummaryMessage.encode message
  | .strategyStandingDataMessage message => StrategyStandingDataMessage.encode message
  | .contractStandingDataMessage message => ContractStandingDataMessage.encode message
  | .outrightStandingDataMessage message => OutrightStandingDataMessage.encode message
  | .lisPackageStructureMessage message => LisPackageStructureMessage.encode message
  | .startOfSnapshotMessage message => StartOfSnapshotMessage.encode message
  | .endOfSnapshotMessage message => EndOfSnapshotMessage.encode message
  | .channelsConfigurationMessage message => ChannelsConfigurationMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 8427 := by
  cases message with
  | startOfDayMessage inner =>
    simp only [encode, StartOfDayMessage.encode_length]
    omega
  | endOfDayMessage inner =>
    simp only [encode, EndOfDayMessage.encode_length]
    omega
  | healthStatusMessage inner =>
    simp only [encode, HealthStatusMessage.encode_length]
    omega
  | technicalNotificationMessage inner =>
    simp only [encode, TechnicalNotificationMessage.encode_length]
    omega
  | marketUpdateMessage inner =>
    have bound_inner := MarketUpdateMessage.encode_length_le inner
    simp only [encode]
    omega
  | priceUpdateMessage inner =>
    have bound_inner := PriceUpdateMessage.encode_length_le inner
    simp only [encode]
    omega
  | fullTradeInformationMessage inner =>
    have bound_inner := FullTradeInformationMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketStatusChangeMessage inner =>
    have bound_inner := MarketStatusChangeMessage.encode_length_le inner
    simp only [encode]
    omega
  | timetableMessage inner =>
    have bound_inner := TimetableMessage.encode_length_le inner
    simp only [encode]
    omega
  | standingDataMessage inner =>
    have bound_inner := StandingDataMessage.encode_length_le inner
    simp only [encode]
    omega
  | realTimeIndexMessage inner =>
    simp only [encode, RealTimeIndexMessage.encode_length]
    omega
  | statisticsMessage inner =>
    have bound_inner := StatisticsMessage.encode_length_le inner
    simp only [encode]
    omega
  | indexSummaryMessage inner =>
    simp only [encode, IndexSummaryMessage.encode_length]
    omega
  | strategyStandingDataMessage inner =>
    have bound_inner := StrategyStandingDataMessage.encode_length_le inner
    simp only [encode]
    omega
  | contractStandingDataMessage inner =>
    have bound_inner := ContractStandingDataMessage.encode_length_le inner
    simp only [encode]
    omega
  | outrightStandingDataMessage inner =>
    have bound_inner := OutrightStandingDataMessage.encode_length_le inner
    simp only [encode]
    omega
  | lisPackageStructureMessage inner =>
    have bound_inner := LisPackageStructureMessage.encode_length_le inner
    simp only [encode]
    omega
  | startOfSnapshotMessage inner =>
    simp only [encode, StartOfSnapshotMessage.encode_length]
    omega
  | endOfSnapshotMessage inner =>
    simp only [encode, EndOfSnapshotMessage.encode_length]
    omega
  | channelsConfigurationMessage inner =>
    simp only [encode, ChannelsConfigurationMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 1101 then (StartOfDayMessage.decode bytes).map fun (message, rest) => (.startOfDayMessage message, rest)
  else if tag = 1102 then (EndOfDayMessage.decode bytes).map fun (message, rest) => (.endOfDayMessage message, rest)
  else if tag = 1103 then (HealthStatusMessage.decode bytes).map fun (message, rest) => (.healthStatusMessage message, rest)
  else if tag = 1106 then (TechnicalNotificationMessage.decode bytes).map fun (message, rest) => (.technicalNotificationMessage message, rest)
  else if tag = 1001 then (MarketUpdateMessage.decode bytes).map fun (message, rest) => (.marketUpdateMessage message, rest)
  else if tag = 1003 then (PriceUpdateMessage.decode bytes).map fun (message, rest) => (.priceUpdateMessage message, rest)
  else if tag = 1004 then (FullTradeInformationMessage.decode bytes).map fun (message, rest) => (.fullTradeInformationMessage message, rest)
  else if tag = 1005 then (MarketStatusChangeMessage.decode bytes).map fun (message, rest) => (.marketStatusChangeMessage message, rest)
  else if tag = 1006 then (TimetableMessage.decode bytes).map fun (message, rest) => (.timetableMessage message, rest)
  else if tag = 1007 then (StandingDataMessage.decode bytes).map fun (message, rest) => (.standingDataMessage message, rest)
  else if tag = 1008 then (RealTimeIndexMessage.decode bytes).map fun (message, rest) => (.realTimeIndexMessage message, rest)
  else if tag = 1009 then (StatisticsMessage.decode bytes).map fun (message, rest) => (.statisticsMessage message, rest)
  else if tag = 1011 then (IndexSummaryMessage.decode bytes).map fun (message, rest) => (.indexSummaryMessage message, rest)
  else if tag = 1012 then (StrategyStandingDataMessage.decode bytes).map fun (message, rest) => (.strategyStandingDataMessage message, rest)
  else if tag = 1013 then (ContractStandingDataMessage.decode bytes).map fun (message, rest) => (.contractStandingDataMessage message, rest)
  else if tag = 1014 then (OutrightStandingDataMessage.decode bytes).map fun (message, rest) => (.outrightStandingDataMessage message, rest)
  else if tag = 1016 then (LisPackageStructureMessage.decode bytes).map fun (message, rest) => (.lisPackageStructureMessage message, rest)
  else if tag = 2101 then (StartOfSnapshotMessage.decode bytes).map fun (message, rest) => (.startOfSnapshotMessage message, rest)
  else if tag = 2102 then (EndOfSnapshotMessage.decode bytes).map fun (message, rest) => (.endOfSnapshotMessage message, rest)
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
  | startOfDayMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, StartOfDayMessage.encode_length]
    omega
  | endOfDayMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EndOfDayMessage.encode_length]
    omega
  | healthStatusMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, HealthStatusMessage.encode_length]
    omega
  | technicalNotificationMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, TechnicalNotificationMessage.encode_length]
    omega
  | marketUpdateMessage inner =>
    have bound_inner := MarketUpdateMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | priceUpdateMessage inner =>
    have bound_inner := PriceUpdateMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | fullTradeInformationMessage inner =>
    have bound_inner := FullTradeInformationMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | marketStatusChangeMessage inner =>
    have bound_inner := MarketStatusChangeMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | timetableMessage inner =>
    have bound_inner := TimetableMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | standingDataMessage inner =>
    have bound_inner := StandingDataMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | realTimeIndexMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, RealTimeIndexMessage.encode_length]
    omega
  | statisticsMessage inner =>
    have bound_inner := StatisticsMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | indexSummaryMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, IndexSummaryMessage.encode_length]
    omega
  | strategyStandingDataMessage inner =>
    have bound_inner := StrategyStandingDataMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | contractStandingDataMessage inner =>
    have bound_inner := ContractStandingDataMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | outrightStandingDataMessage inner =>
    have bound_inner := OutrightStandingDataMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | lisPackageStructureMessage inner =>
    have bound_inner := LisPackageStructureMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | startOfSnapshotMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, StartOfSnapshotMessage.encode_length]
    omega
  | endOfSnapshotMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EndOfSnapshotMessage.encode_length]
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

end Omi.EuronextOptiqStreamproSbeV669
