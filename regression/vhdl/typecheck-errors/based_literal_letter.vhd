-- IEEE 1076-2008 15.5.3: a letter in a based integer shall be less
-- than the base
entity based_literal_letter is port(o : out integer); end;
architecture rtl of based_literal_letter is
begin
  o <= 10#1f#;
end;
