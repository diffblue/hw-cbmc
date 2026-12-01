-- IEEE 1076-2008 15.8: an underline in a bit string separates two
-- characters; two underlines cannot be adjacent
entity bit_string_underscore_double is port(o : out bit_vector(3 downto 0)); end;
architecture rtl of bit_string_underscore_double is
begin
  o <= b"10__10";
end;
