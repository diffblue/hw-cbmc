-- IEEE 1076-2008 15.5.3: "the base and the extended digits ... shall be
-- in the range 2 to 16"; "a letter in a based integer shall be less
-- than the base", and so shall a digit. 2 is not a digit of base 2.
entity based_literal_digit is
  port(o : out integer);
end;
architecture rtl of based_literal_digit is
begin
  o <= 2#102#; -- illegal: digit 2 in base 2
end;
