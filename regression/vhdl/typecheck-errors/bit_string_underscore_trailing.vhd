-- IEEE 1076-2008 15.8: an underline in a bit string separates two
-- characters; it cannot be the last character
entity bit_string_underscore_trailing is port(o : out bit_vector(3 downto 0)); end;
architecture rtl of bit_string_underscore_trailing is
begin
  o <= x"A_";
end;
