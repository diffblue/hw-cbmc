-- IEEE 1076-2008 15.7: a double quote inside a string literal is
-- written as two double quotes; "1""0" is the three characters 1 " 0,
-- and " is not a value of bit
entity string_doubled_quote is
  port(o : out bit_vector(2 downto 0));
end;
architecture rtl of string_doubled_quote is
begin
  o <= "1""0";
end;
