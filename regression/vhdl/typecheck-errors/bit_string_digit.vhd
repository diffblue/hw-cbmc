-- IEEE 1076-2008 15.8: the extended digits of an octal bit string are
-- 0 to 7
entity bit_string_digit is port(o : out bit_vector(5 downto 0)); end;
architecture rtl of bit_string_digit is
begin
  o <= o"18";
end;
