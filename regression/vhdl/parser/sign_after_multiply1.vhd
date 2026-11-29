-- IEEE 1076-2008 9.1: term ::= factor { multiplying_operator factor };
-- a factor cannot start with a sign
entity sign_after_multiply1 is port(a, b : in integer; o : out integer); end;
architecture rtl of sign_after_multiply1 is
begin
  o <= a * +b;
end;
