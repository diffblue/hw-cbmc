-- IEEE 1076-2008 9.3.6: in a type conversion "the type of the operand
-- shall be determinable independent of the context (in particular,
-- independent of the target type)"; sweet is a literal of both grapes
-- and oranges. VESTs tc2514.
entity type_conversion_overloaded_literal is
end;
architecture rtl of type_conversion_overloaded_literal is
  type grapes is (sweet, sour);
  type oranges is (sweet, bitter);
  signal g : grapes;
begin
  g <= grapes(sweet); -- illegal: sweet is ambiguous
end;
