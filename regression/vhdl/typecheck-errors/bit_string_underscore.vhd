-- IEEE 1076-2008 15.8: bit_value ::= graphic_character { [ underline ]
-- graphic_character }; an underline may only separate two characters,
-- not lead, trail or be doubled. VESTs tc2749, tc2750, tc2751.
entity bit_string_underscore is
  port(o : out bit_vector(3 downto 0));
end;
architecture rtl of bit_string_underscore is
begin
  o <= b"_1010"; -- illegal: leading underline
end;
