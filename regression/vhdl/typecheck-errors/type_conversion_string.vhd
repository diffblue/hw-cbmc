-- IEEE 1076-2008 9.3.6: in a type conversion "the type of the operand
-- shall be determinable independent of the context (in particular,
-- independent of the target type)"; a string literal takes its type
-- from the context. bit_vector'("0101") would be the qualified
-- expression.
entity type_conversion_string is
  port(o : out bit_vector(3 downto 0));
end;
architecture rtl of type_conversion_string is
begin
  o <= bit_vector("0101"); -- illegal: the type of "0101" is not known
end;
