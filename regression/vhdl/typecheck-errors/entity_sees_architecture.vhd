-- IEEE 1076-2008 12.1 and 12.3: the declarative region of an
-- architecture body is nested inside that of its entity; declarations of
-- the architecture are not visible in the entity.
entity entity_sees_architecture is
  port(a : in bit);
begin
  assert s = a; -- illegal: s is declared in the architecture
end;
architecture rtl of entity_sees_architecture is
  signal s : bit;
begin
end;
