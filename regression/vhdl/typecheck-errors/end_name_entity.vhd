-- IEEE 1076-2008 3.2.1: "If a simple name appears at the end of an
-- entity declaration, it shall repeat the identifier of the entity
-- declaration."
entity end_name_entity is
end wrong; -- illegal: does not repeat end_name_entity
architecture rtl of end_name_entity is
begin
end;
