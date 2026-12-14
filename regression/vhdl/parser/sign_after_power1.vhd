-- IEEE 1076-2008 9.1: factor ::= primary [ ** primary ]; the exponent
-- cannot start with a sign
entity sign_after_power1 is port(o : out integer); end;
architecture rtl of sign_after_power1 is
begin
  o <= 2 ** -1;
end;
