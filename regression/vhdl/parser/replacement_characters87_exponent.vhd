-- IEEE 1076-1987 13.10: : for both # of a based literal, with an
-- exponent, and in a based real literal (lexing only; the type checker
-- does not support exponents on based literals or based reals)
entity replacement_characters87_exponent is
end;
architecture rtl of replacement_characters87_exponent is
  constant one : integer := 16:E:E1;
  constant two : integer := 2:1010:e+2;
  constant three : real := 5:1234.4321:E-10;
  constant four : real := 16:F.FF:;
begin
end;
