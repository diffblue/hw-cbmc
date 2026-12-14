-- IEEE 1076-2008 9.3.2: the concatenation "0" & 'x' is typed by the
-- context, bit_vector, whose element type bit has no literal 'x'
entity concat_literal_element is
  port(y : out bit);
end;
architecture rtl of concat_literal_element is
  constant b : bit_vector := "0" & 'x';
begin
  y <= b(0);
end;
